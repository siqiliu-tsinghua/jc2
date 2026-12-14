module

public import J2.Section.Value
public import J2.Transfer.Infinity

/-! # Reading boundedness in the chart at infinity -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}

/-- Boundedness at infinity, expressed without Laurent series. -/
def Bounded (f : RatPlane K) : Prop := ∃ A B : Polynomial K, B ≠ 0 ∧
  A.natDegree ≤ B.natDegree ∧ poly K A = poly K B*f

namespace Bounded

theorem number (a : K) : Bounded (base K a) :=
  ⟨C a,1,one_ne_zero,by simp,by simp⟩

theorem inverse : Bounded (poly K X)⁻¹ :=
  ⟨1,X,X_ne_zero,by simp,by rw [map_one,mul_inv_cancel₀ (nz X_ne_zero)]⟩

theorem fraction (hd : D ≠ 0) (hr : R.natDegree ≤ D.natDegree) :
    Bounded (poly K R / poly K D) :=
  ⟨R,D,hd,hr,(mul_div_cancel₀ _ (nz hd)).symm⟩

theorem mul (h : Bounded f) (k : Bounded g) : Bounded (f*g) := by
  obtain ⟨A,B,hb,ha,hf⟩ := h
  obtain ⟨U,V,hv,hu,hg⟩ := k
  refine ⟨A*U,B*V,mul_ne_zero hb hv,?_,by rw [map_mul,map_mul,hf,hg]; ring⟩
  rw [natDegree_mul hb hv]
  exact natDegree_mul_le.trans (Nat.add_le_add ha hu)

theorem add (h : Bounded f) (k : Bounded g) : Bounded (f+g) := by
  obtain ⟨A,B,hb,ha,hf⟩ := h
  obtain ⟨U,V,hv,hu,hg⟩ := k
  refine ⟨A*V+B*U,B*V,mul_ne_zero hb hv,?_,?_⟩
  · rw [natDegree_mul hb hv]
    exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  rw [map_add,map_mul,map_mul,map_mul,hf,hg]
  ring

theorem pair (h : Bounded f) (k : Bounded g) (P : Plane K) :
    Bounded (atPair (base K) f g P) :=
  stable h k number add mul P

theorem constant (h : Bounded f) (he : poly K A = f) : ∃ c : K, A = C c := by
  obtain ⟨U,V,hv,hu,ht⟩ := h
  by_cases ha : A = 0
  · exact ⟨0,by rw [ha,map_zero]⟩
  rw [← he,← map_mul] at ht
  rw [inject K ht,natDegree_mul hv ha] at hu
  exact ⟨_,eq_C_of_natDegree_eq_zero (by omega)⟩

end Bounded

theorem along_at (v w : RatPlane K) (p : Polynomial K) :
    atPair (base K) v w (along p) = p.eval₂ (base K) v := by
  induction p using Polynomial.induction_on with
  | C c => rw [along_C,at_C,eval₂_C]
  | add p q hp hq => rw [map_add,map_add,eval₂_add,hp,hq]
  | monomial n a ih => rw [pow_succ,← mul_assoc,map_mul,map_mul,along_X,at_x,eval₂_mul,eval₂_X,ih]

theorem eval_poly (A : Polynomial K) : A.eval₂ (base K) (poly K X) = poly K A := by
  induction A using Polynomial.induction_on with
  | C c => rw [eval₂_C,poly_C]
  | add p q hp hq => rw [map_add,eval₂_add,hp,hq]
  | monomial n a ih => rw [pow_succ,← mul_assoc,map_mul,eval₂_mul,eval₂_X,ih]

/-- A section agreeing with the centre to the prescribed depth gives a bounded
output. Both substitutions are identities in the rational function field. -/
theorem at_depth {n l : ℕ} {p : Polynomial K} (h : Bound (dir 1 1) P n)
    (hd : Light.Deep l n (translateY p (atInfinity n P))) (hg : Bounded g)
    (he : (poly K X)⁻¹^l*g + p.eval₂ (base K) (poly K X)⁻¹ = (poly K X)⁻¹*f) :
    Bounded (graph f P) := by
  let u := (poly K X)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (nz X_ne_zero)
  obtain ⟨U,hU⟩ := deep_iff_dvd.mp hd
  have hb := congrArg (atPair (base K) u g) hU
  rw [at_subst,at_x,map_add,map_mul,map_pow,at_x,at_y,along_at,
    show u^l*g+p.eval₂ (base K) u = u*f from he,atInfinity,at_reindex h _ hu,
    dir_zero,dir_one,zpow_neg_one,zpow_natCast,inv_mul_cancel_left₀ hu,
    map_mul,map_pow,at_x] at hb
  have hh := mul_left_cancel₀ (pow_ne_zero n hu) hb
  rw [show u⁻¹ = poly K X by simp [u]] at hh
  exact (show graph f P = _ from hh).symm ▸ Bounded.inverse.pair hg U

end J2.Section
