/* C code produced by gperf version 2.7 */
/* Command-line: gperf -L C -F , 0, 0 -p -j1 -i 1 -g -o -t -G -N is_reserved_word -k1,3,$ /home/nickc/work/sources/devo/gcc/c-parse.gperf  */
/* Command-line: gperf -L C -F ', 0, 0' -p -j1 -i 1 -g -o -t -N is_reserved_word -k1,3,$ c-parse.gperf  */ 
struct resword { const char *name; short token; enum rid rid; };
#ifdef __GNUC__
__inline
#endif
static unsigned int hash PARAMS ((const char *, unsigned int));
#ifdef __GNUC__
__inline
#endif
struct resword *is_reserved_word PARAMS ((const char *, unsigned int));

#define TOTAL_KEYWORDS 96
#define MIN_WORD_LENGTH 2
#define MAX_WORD_LENGTH 20
#define MIN_HASH_VALUE 18
#define MAX_HASH_VALUE 199
/* maximum key range = 182, duplicates = 0 */

#ifdef __GNUC__
__inline
#endif
static unsigned int
hash (str, len)
     register const char *str;
     register unsigned int len;
{
  static unsigned char asso_values[] =
    {
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200,  62, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200,   1, 200,  12,  66,  28,
       44,   9,  34,  59,   7,  26, 200,   3,  83,  47,
       53,  60,  55, 200,  20,   6,  17,  63,  17,   2,
        5,   1,   4, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
      200, 200, 200, 200, 200, 200
    };
  register int hval = len;

  switch (hval)
    {
      default:
      case 3:
        hval += asso_values[(unsigned char)str[2]];
      case 2:
      case 1:
        hval += asso_values[(unsigned char)str[0]];
        break;
    }
  return hval + asso_values[(unsigned char)str[len - 1]];
}

static struct resword wordlist[] =
  {
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"__signed__", TYPESPEC, RID_SIGNED},
    {"", 0, 0}, {"", 0, 0},
    {"__asm__", ASM_KEYWORD, NORID},
    {"", 0, 0}, {"", 0, 0},
    {"__extension__", EXTENSION, NORID},
    {"__alignof__", ALIGNOF, NORID},
    {"", 0, 0},
    {"__attribute__", ATTRIBUTE, NORID},
    {"else", ELSE, NORID},
    {"__typeof__", TYPEOF, NORID},
    {"__real__", REALPART, NORID},
    {"__volatile__", TYPE_QUAL, RID_VOLATILE},
    {"", 0, 0},
    {"__attribute", ATTRIBUTE, NORID},
    {"__restrict__", TYPE_QUAL, RID_RESTRICT},
    {"", 0, 0},
    {"__imag__", IMAGPART, NORID},
    {"__volatile", TYPE_QUAL, RID_VOLATILE},
    {"__inline__", SCSPEC, RID_INLINE},
    {"__const__", TYPE_QUAL, RID_CONST},
    {"__iterator__", SCSPEC, RID_ITERATOR},
    {"__complex__", TYPESPEC, RID_COMPLEX},
    {"while", WHILE, NORID},
    {"__complex", TYPESPEC, RID_COMPLEX},
    {"__inline", SCSPEC, RID_INLINE},
    {"switch", SWITCH, NORID},
    {"", 0, 0},
    {"case", CASE, NORID},
    {"__restrict", TYPE_QUAL, RID_RESTRICT},
    {"struct", STRUCT, NORID},
    {"sizeof", SIZEOF, NORID},
    {"restrict", TYPE_QUAL, RID_RESTRICT},
    {"static", SCSPEC, RID_STATIC},
    {"__const", TYPE_QUAL, RID_CONST},
    {"", 0, 0}, {"", 0, 0},
    {"__alignof", ALIGNOF, NORID},
    {"__iterator", SCSPEC, RID_ITERATOR},
    {"_asm", ASM_KEYWORD, NORID         /* CYGNUS LOCAL _asm */},
    {"__signed", TYPESPEC, RID_SIGNED},
    {"__typeof", TYPEOF, NORID},
    {"__msvc_asm__", TYPE_QUAL, RID_MSVC_ASM /* CYGNUS LOCAL msvc */},
    {"if", IF, NORID},
    {"int", TYPESPEC, RID_INT},
    {"char", TYPESPEC, RID_CHAR},
    {"__asm", ASM_KEYWORD, NORID},
    {"", 0, 0}, {"", 0, 0},
    {"__ptrbase__", PTR_BASE, NORID},
    {"__ptrvalue__", PTR_VALUE, NORID},
    {"__ptrextent__", PTR_EXTENT, NORID},
    {"", 0, 0},
    {"id", OBJECTNAME, RID_ID},
    {"", 0, 0},
    {"__ptrbase", PTR_BASE, NORID},
    {"__ptrvalue", PTR_VALUE, NORID},
    {"oneway", TYPE_QUAL, RID_ONEWAY},
    {"for", FOR, NORID},
    {"__unbounded__", TYPE_QUAL, RID_UNBOUNDED},
    {"__bounded__", TYPE_QUAL, RID_BOUNDED},
    {"", 0, 0},
    {"in", TYPE_QUAL, RID_IN},
    {"@defs", DEFS, NORID},
    {"break", BREAK, NORID},
    {"__ptrextent", PTR_EXTENT, NORID},
    {"extern", SCSPEC, RID_EXTERN},
    {"", 0, 0}, {"", 0, 0},
    {"short", TYPESPEC, RID_SHORT},
    {"", 0, 0}, {"", 0, 0},
    {"void", TYPESPEC, RID_VOID},
    {"__imag", IMAGPART, NORID},
    {"auto", SCSPEC, RID_AUTO},
    {"__label__", LABEL, NORID},
    {"", 0, 0},
    {"return", RETURN, NORID},
    {"out", TYPE_QUAL, RID_OUT},
    {"continue", CONTINUE, NORID},
    {"@private", PRIVATE, NORID},
    {"@selector", SELECTOR, NORID},
    {"bycopy", TYPE_QUAL, RID_BYCOPY},
    {"default", DEFAULT, NORID},
    {"const", TYPE_QUAL, RID_CONST},
    {"", 0, 0}, {"", 0, 0},
    {"do", DO, NORID},
    {"register", SCSPEC, RID_REGISTER},
    {"inout", TYPE_QUAL, RID_INOUT},
    {"asm", ASM_KEYWORD, NORID},
    {"__real", REALPART, NORID},
    {"", 0, 0},
    {"typeof", TYPEOF, NORID},
    {"typedef", SCSPEC, RID_TYPEDEF},
    {"", 0, 0},
    {"signed", TYPESPEC, RID_SIGNED},
    {"float", TYPESPEC, RID_FLOAT},
    {"volatile", TYPE_QUAL, RID_VOLATILE},
    {"", 0, 0},
    {"__unbounded", TYPE_QUAL, RID_UNBOUNDED},
    {"__bounded", TYPE_QUAL, RID_BOUNDED},
    {"unsigned", TYPESPEC, RID_UNSIGNED},
    {"double", TYPESPEC, RID_DOUBLE},
    {"enum", ENUM, NORID},
    {"inline", SCSPEC, RID_INLINE},
    {"byref", TYPE_QUAL, RID_BYREF},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"@encode", ENCODE, NORID},
    {"", 0, 0}, {"", 0, 0},
    {"@interface", INTERFACE, NORID},
    {"", 0, 0},
    {"@protected", PROTECTED, NORID},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"goto", GOTO, NORID},
    {"", 0, 0},
    {"__builtin_va_arg", VA_ARG, NORID},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"union", UNION, NORID},
    {"@compatibility_alias", ALIAS, NORID},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"@class", CLASS, NORID},
    {"", 0, 0}, {"", 0, 0},
    {"@public", PUBLIC, NORID},
    {"", 0, 0}, {"", 0, 0},
    {"@end", END, NORID},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"", 0, 0},
    {"@protocol", PROTOCOL, NORID},
    {"", 0, 0}, {"", 0, 0},
    {"@implementation", IMPLEMENTATION, NORID},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
    {"long", TYPESPEC, RID_LONG}
  };

#ifdef __GNUC__
__inline
#endif
struct resword *
is_reserved_word (str, len)
     register const char *str;
     register unsigned int len;
{
  if (len <= MAX_WORD_LENGTH && len >= MIN_WORD_LENGTH)
    {
      register int key = hash (str, len);

      if (key <= MAX_HASH_VALUE && key >= 0)
        {
          register const char *s = wordlist[key].name;

          if (*str == *s && !strcmp (str + 1, s + 1))
            return &wordlist[key];
        }
    }
  return 0;
}
