module

public import J2.ThreeEightyFour.TriadDirection

/-! # Exclusion of the two horizontal orbits in row 7 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Triad
open MvPolynomial (pderiv)
variable {p q : Place K} {t : Packet K 8}

omit [CharZero K] [IsAlgClosed K] in
theorem Chart.root (h : Chart b u f g p q) (hg : g.eval a = 0) :
    (base b).eval a ≠ 0 := by
  rw [base,eval_mul,eval_X,eval_sub,eval_X,eval_C]
  exact mul_ne_zero (fun ha => h.eval_L (ha ▸ hg))
    (sub_ne_zero.mpr (fun ha => h.eval_R (ha ▸ hg)))

omit [CharZero K] [IsAlgClosed K] in
theorem critical (h : Chart b u f g p q) (hk : Keller P Q) (ht : t.Aligned g)
    (he : along (base b)^8*P = t.expand b u f g) (hg : g.eval a = 0) : False := by
  have hd := h.root hg
  let y₀ := f.eval a / ((base b).eval a)^2
  have hw : Ray.atPair a y₀ (W b f) = 0 := by
    simp [W,y₀,mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
  have hs (x y : K) : (Ray.mk a y₀ x y).delta P = 0 := by
    have hb : (Ray.mk a y₀ x y).Rate (along (base b))
        (x*(derivative (base b)).eval a / (base b).eval a) := by
      rw [Ray.Rate,Ray.horizontal,Ray.at_along]
      exact (div_mul_cancel₀ _ hd).symm
    exact (Direction.singular hb hw hg u).stationary ht he hd
  exact Ray.regular hk a y₀ (by simpa [Ray.delta] using hs 1 0)
    (by simpa [Ray.delta] using hs 0 1)

theorem midpoint (h : Chart b u f g p q) (hs : Rows P b c f) (hk : Keller P Q)
    (ht : t.Aligned g) (he : along (base b)^8*P = t.expand b u f g)
    (hg : derivative g = 0) : False := by
  let a := b/2
  have hd : (base b).eval a ≠ 0 := by
    rw [base,eval_mul,eval_X,eval_sub,eval_X,eval_C,show a-b = -a by unfold a; ring]
    exact mul_ne_zero (div_ne_zero h.bn (by norm_num))
      (neg_ne_zero.mpr (div_ne_zero h.bn (by norm_num)))
  have hb : (derivative (base b)).eval a = 0 := by
    simp [base,derivative_mul,a]
    ring
  obtain ⟨y₀,hy⟩ := hs.vertical hd
  let v := -Ray.atPair a y₀ (pderiv 0 (W b f)) / ((base b).eval a)^2
  let r := Ray.mk a y₀ 1 v
  have hD : r.Rate (along (base b)) (2*0) := by simp [Ray.Rate,Ray.horizontal,r,hb]
  have hW : r.Rate (W b f) (-0) := by
    simp [Ray.Rate,Ray.delta,Smooth.W_dy,r,v,div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  have hG : r.Rate (along g) 0 := by simp [Ray.Rate,Ray.horizontal,hg]
  have hx := (Direction.regular hD hW hG u).stationary ht he hd
  exact Ray.regular hk a y₀ (by simpa [r,Ray.delta,hy] using hx) hy

theorem Pair.impossible (hp : Pair P Q b) : False := by
  obtain ⟨c,f,hs⟩ := hp.rows
  obtain ⟨u,g,p,q,h,hl,hr⟩ := hs.chart hp
  obtain ⟨t,he⟩ := hs.packet hp h hl hr
  have ht := Packet.aligned h hs hp hl hr he
  obtain ⟨_,_,k⟩ := hp.left
  by_cases hg : g.degree = 0
  · exact midpoint h hs k.minimal.keller ht he
      (by rw [eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some hg),derivative_C])
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g hg
  exact critical h k.minimal.keller ht he ha

end Triad

theorem track07 (g : Routed P Q H z 3 4 80 16 40 16 8 3 8 5 5 ⟨40,8,[]⟩) : False := by
  obtain ⟨_,_,_,h⟩ := Triad.input g
  exact h.impossible

end J2.ThreeEightyFour
