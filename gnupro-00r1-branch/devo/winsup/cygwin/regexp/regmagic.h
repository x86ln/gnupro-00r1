/*	$Id: regmagic.h,v 1.2 2000/06/22 19:09:49 cgf Exp $ */

/*
 * The first byte of the regexp internal "program" is actually this magic
 * number; the start node begins in the second byte.
 */
#define	MAGIC	0234
