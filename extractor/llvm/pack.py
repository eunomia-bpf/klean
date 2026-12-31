"""Declarative target conventions shared by extraction and certificate caching."""
import tomllib


def target_spec(value):
    """Validate optional conventions without supplying platform defaults."""
    if not isinstance(value, dict) or value.keys() - {
            "err_ptr_range", "untrusted_addrspaces", "stack_limit_bytes"}:
        raise ValueError("invalid [target] fields")
    out = {}
    if "err_ptr_range" in value:
        bounds = value["err_ptr_range"]
        if (not isinstance(bounds, list) or len(bounds) != 2
                or any(type(n) is not int for n in bounds) or bounds[0] > bounds[1]):
            raise ValueError("target.err_ptr_range expects ordered inclusive integer bounds")
        out["err_ptr_range"] = list(bounds)
    if "untrusted_addrspaces" in value:
        spaces = value["untrusted_addrspaces"]
        if (not isinstance(spaces, list)
                or any(type(n) is not int or not 0 <= n < 2**24 for n in spaces)
                or len(set(spaces)) != len(spaces)):
            raise ValueError("target.untrusted_addrspaces expects distinct 24-bit unsigned integers")
        out["untrusted_addrspaces"] = sorted(spaces)
    if "stack_limit_bytes" in value:
        limit = value["stack_limit_bytes"]
        if type(limit) is not int or limit <= 0:
            raise ValueError("target.stack_limit_bytes expects a positive integer")
        out["stack_limit_bytes"] = limit
    return out


def read_pack(path):
    with open(path, "rb") as src:
        data = tomllib.load(src)
    if "target" in data:
        data["target"] = target_spec(data["target"])
    return data
