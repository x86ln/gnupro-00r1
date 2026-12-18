/* { dg-options "" } */

struct S { int i; int j[0]; };
struct T { struct S s; int k; };

struct S s1 = { 1, {} };
struct S s2 = { 1, { 2 } };
struct S s3 = { 1, {[0 ... 1] = 2} };

struct T t1 = { 1, {}, 2 };
struct T t2 = { { 1, { 2 } }, 3 }; /* { dg-warning "(excess element|near|nested)" } */
