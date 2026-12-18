/*
 * CRTglob.c
 *
 * This object file defines _CRT_glob to have a value of -1, which will
 * turn on command line globbing by default. If you want to turn off
 * command line globbing include a line
 *
 * int _CRT_glob = 0;
 *
 * in one of your source modules.
 *
 * $Revision: 1.5 $
 * $Author: cgf $
 * $Date: 2000/06/22 19:09:50 $
 *
 */

int _CRT_glob = -1;
