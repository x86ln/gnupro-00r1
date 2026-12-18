main()
{
    int         is = -32768 ;
    unsigned int    iu = 0 ;
    unsigned int    ua ;

    ua = ( iu >= is ) ? iu : is ;

    if( ua == is ) 
        exit (0);
    abort ();
}

