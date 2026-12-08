# Norms and bad-involution diagonals do not force the good diagonal to vanish

Refs #3, #54, #69, and research/strategies/semisimple-commutator-mixed-norm.md. This refutes a tempting *linear-module shortcut*, not Lucchini 20.49. The mixed defects at order-four elements are indispensable.

Let D be any finite field of characteristic two, W=M_2(D), H=SL_2(D), Q=W semidirect H. Fix a nonzero F2-linear functional ell:D->F2, let f(w)=ell(det(w)), and let P(w,u)=f(w+u)+f(w)+f(u) be its polar form. P is alternating and nondegenerate over F2: the D-bilinear determinant polar form is nondegenerate, so for nonzero w its values as u varies fill D, and ell does not vanish identically. Both f and P are H-invariant.

The auxiliary claim under test is: if a symplectic F2[Q]-module has vanishing norm 1+q+q^2+q^3 for every BAD 2-element q, and B(v,qv)=0 for every v and every BAD involution q, then B(v,wv)=0 for every good base element w. Here BAD means a 2-element other than a full-rank base element. The claim is false even for a module of dimension 10 when D=F4.

Set V=F2 + W + F2, with
    B((a,u,b),(c,v,d)) = a*d+c*b+P(u,v).
This form is nondegenerate and alternating. Define the action
    rho((w,h))(a,u,b) = (a, h*u+a*w, b+P(w,h*u)+a*f(w)).
It is linear in (a,u,b). The quadratic identity for f and H-invariance give rho((w,h))*rho((t,k))=rho((w+h*t,h*k)); explicitly, the new last coordinate is b+P(t,k*u)+a*f(t)+P(w,h*k*u)+a*P(w,h*t)+a*f(w), which is exactly the last coordinate for the product. The same identities show B is invariant: the extra terms P(w,h*v), P(w,h*u) cancel in pairs, and the two terms a*c*f(w) cancel.

For a BAD involution q=(w,h), h^2=1 and h*w=w. The diagonal is
    B((a,u,b),rho(q)(a,u,b))
      = a*(P(w,h*u)+P(w,u))+a*f(w)+P(u,h*u).
If h=1 then f(w)=0 by rank deficiency. If h!=1 then the fixed space of h in D^2 is a line, so w has rank <=1 and f(w)=0. The first two polar terms cancel by invariance, and P(u,h*u)=f((1+h)u)=0 since the columns of (1+h)u lie on that fixed line. Thus every bad involution has zero diagonal on every vector.

For a BAD element q=(w,h) of order four, h is a nonidentity involution, s=(1+h)w is nonzero rank one, q^2=(s,1), and h*s=s. In characteristic two the norm factors as (1+rho(q))(1+rho(q^2)). The second factor maps (a,u,b) to (0,a*s,P(s,u)) because f(s)=0. Applying the first factor gives (0,0,a*P(w,s))=0: indeed P(w,s)=f(h*w)+f(w)+f(s)=0. Norms also vanish trivially for elements of order dividing two. Hence every BAD norm vanishes.

But for any full-rank w with f(w)=1, taking v=(1,0,0) gives B(v,rho((w,1))v)=1. Such w exists because ell is nonzero. In contrast, the mixed class-two identity with a central commutator requires rho(q)^2=1 for every forbidden order-four q, by nondegeneracy (see the strategy note). Here rho(q)^2=rho((s,1)) is not identity for s!=0, as it moves (1,0,0). Thus this module fails precisely the missing order-four mixed condition. It cannot be claimed to arise from a selective group extension.

Reproduce: python3 Lucchini/Research/crown_norm_only_module_check.py. Python 3.13.5 exact run for D=F4: dimension 10, 15360 action elements (generator consistency), 3916 BAD norms, 323584 BAD-involution diagonal checks including identity, 120 good diagonal witnesses, all 3600 BAD order-four mixed constraints fail. The paper argument works for all D; the finite computation is a regression, not a group library search. No Lean or repository verifier run. Independent review is required.
