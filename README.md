# gnupro-00r1

The source of Cygnus/Red Hat's GNUPro 00r1 toolchain (gcc 2.96, binutils, gas, ld, gdb and the rest of the Cygnus
`devo` tree), recovered from Red Hat's internal CVS repository in December 2026.

| Tag | What it is | gcc identifies itself as |
|---|---|---|
| [`as-received`](../../tree/as-received) | the `gnupro-00r1` branch through its last commit (top ChangeLog entry 20 March 2001; `gcc/ChangeLog` 14 February 2001), plus `gnupro-00r1-release.diff`, exactly as received | `2.96-gnupro-00r1p1` |
| [`gnupro-00r1-release`](../../tree/gnupro-00r1-release) | the released source: `gnupro-00r1-release.diff` applied in reverse to the branch (378 files) | `2.96-gnupro-00r1` |

The tree is under [`gnupro-00r1-branch/devo/`](gnupro-00r1-branch/devo/). It carries Cygnus's own records: 34
`ChangeLog.Cygnus` files, the `CYGNUS` notice, and `release-info` (product `comp-tools`, release `gnupro-00r1p1`,
installed under `/opt/redhat`).

## Where it came from

In December 2026 Brendan Conoboy of Red Hat, with Matt Galgoci and Mike Reamy, found a NetApp holding a complete copy of
the Cygnus-era GNUPro CVS repository, with the tags `PentiumIII-010221-release`, `xscale-010413-release` and
`gnupro-00r1-release`. The repository as a whole can't be published (its head branch carries other projects' work
behind redact markers), but the gnupro and xscale sources were released publicly at the time, and Brendan sent each
branch through the last commit the releases were built from, with a diff from the branch to each release tag. The
archive he sent, `gnupro-00r1-sources.tar.xz`, also holds the xscale branch, which is published on its own as
[gnupro-xscale-000907](https://github.com/x86ln/gnupro-xscale-000907).

## Why it matters

Cygnus built many embedded compilers from its internal gcc 2.96 tree of 2000, among them the PlayStation 2's EE
compiler, `ee-gcc 2.96-ee-001003-1`, whose source was never released. This is not that compiler (it has no R5900
port), but it is the same 2.96 line in the same months, against which reconstructions of the EE compiler can be checked.

## Verifying it

```
sha256  845ebbfd754f0141940528b0803d892e2ace353e983eed5f95af789e204464a4  gnupro-00r1-sources.tar.xz
```

`git archive as-received` gives back the archive's 22,116 files under `gnupro-00r1-branch/` and the diff, byte for
byte, with their executable bits. Git does not keep empty directories (22, left by the CVS checkout), file owners or
timestamps; the archive is the reference for those. It has no symbolic links. The archive is also preserved at the
Internet Archive: [gnupro-00r1-xscale-sources-2001](https://archive.org/details/gnupro-00r1-xscale-sources-2001).

To reproduce the release yourself: `cd gnupro-00r1-branch/devo && patch -R -p0 < ../../gnupro-00r1-release.diff`.

## Licence

This is free software. The parts carry their own licences, the GNU General Public License and the GNU Library General
Public License (`COPYING`, `COPYING.LIB` at the top of `devo/` and in each part), with newlib's notice in
`COPYING.NEWLIB`. Each file's own notice governs it.

## Thanks

To Brendan Conoboy, Matt Galgoci and Mike Reamy of Red Hat, who found this and sent it, and to the many people whose
work is recorded in its ChangeLogs.

Preserved and published by Sham Hatwitch.
