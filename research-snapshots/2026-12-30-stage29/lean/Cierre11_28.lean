import Techo11_28
import Check11_28
namespace Cubic850.Momentos26.Cert11

theorem checks : Checks11 := by
  intro i
  obtain ⟨hp,hk⟩ := verifiedP i
  unfold params at hp
  exact ⟨hp.2.1,hp.2.2.1,hp.2.2.2,hk,verifiedT i⟩

theorem techo11 : Cubic850.N13V.Techo11 := techo_from_checks checks

end Cubic850.Momentos26.Cert11

namespace Cubic850

theorem once850 {p q a b c d t : ℕ} (h : Baja23 p q a b c d t 11) : False :=
  N13V.once_condicional Momentos26.Cert11.techo11 h

theorem cinco850 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hdb : d < b) :
    u ∈ [3,5,7,9,15] :=
  cinco_condicional Momentos26.Cert11.techo11 h hdb

end Cubic850
#print axioms Cubic850.Momentos26.Cert11.techo11
#print axioms Cubic850.once850
#print axioms Cubic850.cinco850
