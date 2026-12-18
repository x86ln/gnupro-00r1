#!/bin/ksh

# so-thresh.sh
#
# This script is a "wrapper" to use the so-thresh.mk
# Makefile.  See the comments in so-thresh.exp
# regarding why this script exists.

#set -o xtrace
#set -o verbose

srcdir="$1"
objdir="$2"
subdir="$3"

if [ "$srcdir" = "${srcdir#/}" ]
then
    srcdir="$PWD/$srcdir"
fi

if [ "$objdir" = "${objdir#/}" ]
then
    objdir="$PWD/$objdir"
fi

HERE=$PWD
cd $subdir

# genso-thresh expects to have the name "gen*", so it must be in the path.
PATH=$PWD:$PATH

MAKEFLAGS=
make -f ${srcdir}/${subdir}/so-thresh.mk clean require_shlibs all SRCDIR=${srcdir}/${subdir} OBJDIR=${objdir}/${subdir}
STATUS=$?

cd $HERE
echo "return STATUS is $STATUS"

exit $STATUS
