\\ Run with PARI/GP 2.19.1: gp -q -f experiments/known_magnitude_class_numbers.gp
certified(n,d,expected) = {
  my(b = bnfinit(x^2+d*n,1));
  if(bnfcertify(b) != 1 || b.no != expected, error("incorrect class number for ",[n,d]));
  b.no
}
check(p,q,h4,h8) = {
  my(n=p*q, e=(h4+h8)/4);
  if(!isprime(p) || !isprime(q) || p>=q || n%8!=1, error("incorrect prime-product data"));
  if((e%2==0) != (kronecker(2,p)==1 && kronecker(2,q)==1), error("incorrect parity"));
  print([n,certified(n,1,h4),certified(n,2,h8),e])
}
iferr(check(5503,8087,8552,3408); check(6571,6779,8556,3408), E, print(E); quit(1));
