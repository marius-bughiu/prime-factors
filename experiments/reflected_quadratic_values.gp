\\ gp -q -f experiments/reflected_quadratic_values.gp
\\ L(1-k,chi) = -d^(k-1)/k times sum_a chi(a) B_k(a/d).
atminus8(n,c) = {
  my(d=c*n, B=bernpol(9));
  -d^8/9*sum(a=1,d,kronecker(-d,a)*subst(B,x,a/d))
}
check(c,x,y) = {
  my(u=atminus8(161,c),v=atminus8(209,c));
  if(u!=x || v!=y || !isfundamental(-161*c) || !isfundamental(-209*c),
    error("incorrect fundamental discriminant or rational value"));
  my(r=(v/u)^2*(161/209)^17);
  if(v<=9*u || r<=1 || r>=(1+1/39000000)^2,
    error("incorrect raw or normalized ratio enclosure"));
  print([c,u,v])
}
iferr(check(4,3967197886791200034960,36450824833902398656980);check(8,1436131649170876935298696,13195253854357976993707336),E,print(E);quit(1));
