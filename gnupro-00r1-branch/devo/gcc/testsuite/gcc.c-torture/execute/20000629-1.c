main()
{
        int i = 0 , j ;
        int a[2] = { 0, 1 } ;

        while ( i == 0 ){
                a[0] = 2 ;
                for ( j = 1 ; j < 2 ; j++) {
                        a[j] = a[j-1] ;
                }
                i++ ;
        }

        if( a[1] != 2 ) 
	  abort ();

	exit (0);
}

