"""Conditional samples for arch_edge.cpp bends. All three entries are supplied."""
from brake_hold import CORNERS, seed, start, braking


def release_rows():
    # Sample each tenth update and the final twelve complete updates.
    for site, h, count in zip(CORNERS[1:4], (-25552, 24832, 7152), (255, 228, 367)):
        pos = (start(site, -1821.4822998046875, -3992.788330078125, 189.6984100341797)
               if site.name == '1155' else seed(site, h, 200, 1))
        end, n, _, _ = braking(site, pos, h, limit=800)
        assert n == count
        for i in range(1, n+1):
            pos, ok, _, _ = braking(site, pos, h, limit=1)
            assert ok == 1
            if i > n-12 or i % 10 == 0:
                print(site.name, i, *pos[:4], h, pos[4])
        assert pos == end


if __name__ == "__main__":
    release_rows()
