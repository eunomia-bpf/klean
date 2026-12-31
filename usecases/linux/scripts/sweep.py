#!/usr/bin/env python3
"""Replay a declarative whole-build projection with the public klean commands."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import time
import tomllib

ROOT = Path(__file__).resolve().parents[3]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, log, lock=None):
    start = time.monotonic()
    with log.open('w') as output:
        subprocess.run((['flock', str(lock)] if lock else []) + list(map(str, command)),
                       cwd=ROOT, stdout=output, stderr=subprocess.STDOUT, check=True)
    return round(time.monotonic() - start, 3)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--build-dir', type=Path, required=True)
    ap.add_argument('--source-dir', type=Path, required=True)
    ap.add_argument('--work-dir', type=Path, required=True)
    ap.add_argument('--pack', type=Path, default=ROOT / 'usecases/linux/packs/sweep.toml')
    ap.add_argument('--lock', type=Path, required=True)
    args = ap.parse_args()
    build, source, work = (p.resolve() for p in (args.build_dir, args.source_dir, args.work_dir))
    # Reports and generated certificates belong outside both input trees.
    if any(work == p or work.is_relative_to(p) for p in (source, build, ROOT)):
        ap.error('--work-dir must be outside source, build and repository')
    work.mkdir(parents=True, exist_ok=False)
    manifest = tomllib.loads(args.pack.read_text())
    rules = args.pack.resolve().parent / manifest['rules']
    inputs = [build / 'compile_commands.json', build / '.config', args.pack, rules]
    before = {str(p): sha(p) for p in inputs}
    revision = subprocess.check_output(['git', '-C', source, 'rev-parse', 'HEAD'], text=True).strip()
    cc = json.loads(inputs[0].read_text())
    scopes = {name: Counter(units=0, functions=0) for name in [*manifest['scopes'], 'other']}

    def scope(unit):
        path = Path(unit)
        if path.is_relative_to(source):
            path = path.relative_to(source)
        name = path.as_posix()
        for key, rule in manifest['scopes'].items():
            prefix = rule['prefix']
            if name == prefix or name.startswith(prefix + '/'):
                return key
        return 'other'

    for entry in cc:
        if entry['file'].endswith('.c'):
            scopes[scope(entry['file'])]['units'] += 1
    extract = ROOT / '.lake/build/bin/klean-extract'
    solve = ROOT / '.lake/build/bin/klean-solve'
    times = {}
    times['extract'] = run([extract, 'llvm', '--build-dir', build, '--work-dir', work / 'ir',
                            '--jobs', '1', '--pack', rules, '--json', work / 'extract.json',
                            '--asm-jsonl', work / 'sites.jsonl'], work / 'extract.log')
    cache = [solve, 'cache', '--build-dir', build, '--work-dir', work / 'ir',
             '--cache', work / 'flow.sqlite', '--pack', rules, '--jobs', '2',
             '--graph-jsonl', work / 'graph.jsonl']
    times['flow_cold'] = run(cache, work / 'flow-cold.log', args.lock)
    times['flow_warm'] = run(cache, work / 'flow-warm.log', args.lock)
    times['asm'] = run([solve, 'asm', work / 'sites.jsonl', '--json', work / 'asm.json',
                        '--mapping', work / 'asm-index.jsonl'], work / 'asm.log', args.lock)
    totals = Counter()
    with (work / 'graph.jsonl').open() as rows:
        for line in rows:
            row = json.loads(line)
            values = scopes[scope(row['unit'])]
            values['functions'] += 1
            values[row['status']] += 1
            for call in row['calls']:
                values[call['kind'] + '_calls'] += call['count']
    for values in scopes.values():
        totals.update(values)
    for name in ['flow-cold', 'flow-warm']:
        stats = json.loads((work / (name + '.log')).read_text().splitlines()[-1])
        if stats['failed_shards'] or stats['candidate'] != stats['checked'] + stats['hits']:
            raise ValueError('incomplete kernel replay: ' + name)
    extraction = json.loads((work / 'extract.json').read_text())
    if totals['functions'] != extraction['functions_total'] or totals['units'] != extraction['tus_parsed']:
        raise ValueError('extraction and Flow populations differ')
    if before != {str(p): sha(p) for p in inputs}:
        raise ValueError('input changed during sweep')
    report = dict(revision=revision, repository_revision=subprocess.check_output(
                      ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                  versions={cmd: subprocess.check_output([cmd, '--version'], text=True).splitlines()[0]
                            for cmd in ('lean', 'clang')},
                  inputs=before, scopes=scopes, totals=totals, seconds=times,
                  assembly=json.loads((work / 'asm.json').read_text()),
                  flow_cold=json.loads((work / 'flow-cold.log').read_text().splitlines()[-1]),
                  flow_warm=json.loads((work / 'flow-warm.log').read_text().splitlines()[-1]))
    (work / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(dict(totals=totals, seconds=times), indent=2))


if __name__ == '__main__':
    main()
