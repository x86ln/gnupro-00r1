/* C code produced by gperf version 2.7 */
/* Command-line: gperf -L C -F , 0, 0 -p -j1 -g -o -t -N is_reserved_word -k1,4,7,$ /home/nickc/work/sources/devo/gcc/cp/gxx.gperf  */
/* Command-line: gperf -L C -F ', 0, 0' -p -j1 -g -o -t -N is_reserved_word -k1,4,$,7 gplus.gperf  */
struct resword { const char *name; short token; enum rid rid;};
#ifdef __GNUC__
__inline
#endif
static unsigned int hash PARAMS ((const char *, unsigned int));
#ifdef __GNUC__
__inline
#endif
struct resword *is_reserved_word PARAMS ((const char *, unsigned int));

#define TOTAL_KEYWORDS 105
#define MIN_WORD_LENGTH 2
#define MAX_WORD_LENGTH 16
#define MIN_HASH_VALUE 5
#define MAX_HASH_VALUE 244
/* maximum key range = 240, duplicates = 0 */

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
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245,   0, 245,  47,  13,  81,
       32,   7, 115,  71,   7,  67, 245,   3,  27,  45,
       27,   0,  20,  21,   3,  16,   0,  24,  51,  11,
       36,  16, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245, 245, 245, 245, 245,
      245, 245, 245, 245, 245, 245
    };
  register int hval = len;

  switch (hval)
    {
      default:
      case 7:
        hval += asso_values[(unsigned char)str[6]];
      case 6:
      case 5:
      case 4:
        hval += asso_values[(unsigned char)str[3]];
      case 3:
      case 2:
      case 1:
        hval += asso_values[(unsigned char)str[0]];
        break;
    }
  return hval + asso_values[(unsigned char)str[len - 1]];
}

#ifdef __GNUC__
__inline
#endif
struct resword *
is_reserved_word (str, len)
     register const char *str;
     register unsigned int len;
{
  static struct resword wordlist[] =
    {
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"or", OROR, RID_UNUSED,},
      {"", 0, 0},
      {"__const", CV_QUALIFIER, RID_CONST},
      {"", 0, 0},
      {"__const__", CV_QUALIFIER, RID_CONST},
      {"", 0, 0}, {"", 0, 0},
      {"__volatile__", CV_QUALIFIER, RID_VOLATILE},
      {"export", SCSPEC, RID_EXPORT,},
      {"operator", OPERATOR, RID_UNUSED,},
      {"__real__", REALPART, RID_UNUSED},
      {"throw", THROW, RID_UNUSED,},
      {"__volatile", CV_QUALIFIER, RID_VOLATILE},
      {"true", CXX_TRUE, RID_UNUSED,},
      {"try", TRY, RID_UNUSED,},
      {"__restrict", CV_QUALIFIER, RID_RESTRICT},
      {"bitor", '|', RID_UNUSED,},
      {"__restrict__", CV_QUALIFIER, RID_RESTRICT},
      {"__asm__", ASM_KEYWORD, RID_UNUSED},
      {"short", TYPESPEC, RID_SHORT,},
      {"else", ELSE, RID_UNUSED,},
      {"__typeof__", TYPEOF, RID_UNUSED},
      {"static_cast", STATIC_CAST, RID_UNUSED,},
      {"__msvc_asm__", CV_QUALIFIER, RID_MSVC_ASM  /* CYGNUS LOCAL msvc */},
      {"switch", SWITCH, RID_UNUSED,},
      {"not", '!', RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0},
      {"or_eq", ASSIGN, RID_UNUSED,},
      {"do", DO, RID_UNUSED,},
      {"template", TEMPLATE, RID_TEMPLATE,},
      {"this", THIS, RID_UNUSED,},
      {"", 0, 0},
      {"__complex__", TYPESPEC, RID_COMPLEX},
      {"", 0, 0},
      {"__real", REALPART, RID_UNUSED},
      {"new", NEW, RID_UNUSED,},
      {"xor", '^', RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0},
      {"typeid", TYPEID, RID_UNUSED,},
      {"struct", AGGR, RID_RECORD,},
      {"extern", SCSPEC, RID_EXTERN,},
      {"", 0, 0},
      {"reinterpret_cast", REINTERPRET_CAST, RID_UNUSED,},
      {"while", WHILE, RID_UNUSED,},
      {"auto", SCSPEC, RID_AUTO,},
      {"delete", DELETE, RID_UNUSED,},
      {"__imag__", IMAGPART, RID_UNUSED},
      {"not_eq", EQCOMPARE, RID_UNUSED,},
      {"", 0, 0},
      {"union", AGGR, RID_UNION,},
      {"__null", CONSTANT, RID_NULL},
      {"double", TYPESPEC, RID_DOUBLE,},
      {"", 0, 0},
      {"return", RETURN_KEYWORD, RID_UNUSED,},
      {"protected", VISSPEC, RID_PROTECTED,},
      {"", 0, 0},
      {"xor_eq", ASSIGN, RID_UNUSED,},
      {"__inline__", SCSPEC, RID_INLINE},
      {"__alignof__", ALIGNOF, RID_UNUSED},
      {"__asm", ASM_KEYWORD, RID_UNUSED},
      {"typename", TYPENAME_KEYWORD, RID_UNUSED,},
      {"break", BREAK, RID_UNUSED,},
      {"__inline", SCSPEC, RID_INLINE},
      {"int", TYPESPEC, RID_INT,},
      {"bool", TYPESPEC, RID_BOOL,},
      {"__complex", TYPESPEC, RID_COMPLEX},
      {"", 0, 0},
      {"and_eq", ASSIGN, RID_UNUSED,},
      {"goto", GOTO, RID_UNUSED,},
      {"__extension__", EXTENSION, RID_UNUSED},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"__attribute__", ATTRIBUTE, RID_UNUSED},
      {"signed", TYPESPEC, RID_SIGNED,},
      {"and", ANDAND, RID_UNUSED,},
      {"__label__", LABEL, RID_UNUSED},
      {"__signed__", TYPESPEC, RID_SIGNED},
      {"__attribute", ATTRIBUTE, RID_UNUSED},
      {"default", DEFAULT, RID_UNUSED,},
      {"", 0, 0},
      {"register", SCSPEC, RID_REGISTER,},
      {"", 0, 0}, {"", 0, 0},
      {"char", TYPESPEC, RID_CHAR,},
      {"private", VISSPEC, RID_PRIVATE,},
      {"__wchar_t", TYPESPEC, RID_WCHAR  /* Unique to ANSI C++ */,},
      {"_asm", ASM_KEYWORD, RID_UNUSED        /* CYGNUS LOCAL _asm */},
      {"asm", ASM_KEYWORD, RID_UNUSED,},
      {"", 0, 0},
      {"namespace", NAMESPACE, RID_UNUSED,},
      {"bitand", '&', RID_UNUSED,},
      {"case", CASE, RID_UNUSED,},
      {"", 0, 0},
      {"enum", ENUM, RID_UNUSED,},
      {"const", CV_QUALIFIER, RID_CONST,},
      {"static", SCSPEC, RID_STATIC,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"explicit", SCSPEC, RID_EXPLICIT,},
      {"", 0, 0},
      {"__builtin_va_arg", VA_ARG, RID_UNUSED},
      {"virtual", SCSPEC, RID_VIRTUAL,},
      {"mutable", SCSPEC, RID_MUTABLE,},
      {"__signed", TYPESPEC, RID_SIGNED},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"class", AGGR, RID_CLASS,},
      {"void", TYPESPEC, RID_VOID,},
      {"continue", CONTINUE, RID_UNUSED,},
      {"for", FOR, RID_UNUSED,},
      {"__imag", IMAGPART, RID_UNUSED},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"using", USING, RID_UNUSED,},
      {"typeof", TYPEOF, RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"compl", '~', RID_UNUSED,},
      {"public", VISSPEC, RID_PUBLIC,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"unsigned", TYPESPEC, RID_UNSIGNED,},
      {"__typeof", TYPEOF, RID_UNUSED},
      {"volatile", CV_QUALIFIER, RID_VOLATILE,},
      {"", 0, 0}, {"", 0, 0},
      {"false", CXX_FALSE, RID_UNUSED,},
      {"sizeof", SIZEOF, RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0},
      {"inline", SCSPEC, RID_INLINE,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"friend", SCSPEC, RID_FRIEND,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"float", TYPESPEC, RID_FLOAT,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"dynamic_cast", DYNAMIC_CAST, RID_UNUSED,},
      {"long", TYPESPEC, RID_LONG,},
      {"catch", CATCH, RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"__alignof", ALIGNOF, RID_UNUSED},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"if", IF, RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"const_cast", CONST_CAST, RID_UNUSED,},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0}, {"", 0, 0},
      {"", 0, 0},
      {"typedef", SCSPEC, RID_TYPEDEF,}
    };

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
