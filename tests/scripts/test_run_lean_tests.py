import unittest

from scripts.run_lean_tests import workers


class WorkersTest(unittest.TestCase):
    def test_caps_jobs(self):
        gib = 2**30
        for memory, jobs in [(4, 1), (6, 1), (8, 2), (9, 3), (16, 4), (128, 4)]:
            self.assertEqual(workers(64, memory * gib), jobs, memory)
        self.assertEqual(workers(1, 128 * gib), 1)

if __name__ == "__main__":
    unittest.main()
