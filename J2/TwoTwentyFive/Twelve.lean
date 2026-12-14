module

public import J2.TwoTwentyFive.Zero
public import J2.Residue.RationalZero
public import J2.Cluster.Normalized

/-! # The ordinary and quadratic tests after the 1/3 split -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open MvPolynomial Residue Cluster

namespace Zero
variable {K : Type*} [Field K] {P Q : Plane K} {v u : K}

def linear (a : K) := (y K-C a*x K)^2

theorem at_third (t : Tie P Q 2 3 12 1 3) (a : K)
    (hv : Value P (linear a*Q) 24 320 19 0) :
    AtIndex (focus 1 3 24 P) (weight a*focus 1 3 36 Q) 24 240 42 0 := by
  have hc : Carry (center 0 P) (center 0 Q) P Q 0 0 := by
    intro G m n i v _ h
    simpa [center] using h
  have hw : Value (center 0 P) (center 0 (linear a*Q)) 24 320 19 0 := by
    simpa [center] using hv
  have he : test 1 3 0 0 (zoom 1 3 0) (linear a) = x K^2*weight a := by
    simp only [test,weight,linear,map_sub,map_zero,map_mul,map_pow,subst_y,subst_x,subst_C]
    ring
  obtain ⟨B,R,hr,h₀⟩ := hc.descend hw (by decide) t.ap t.bp t.first
    t.second he (j := 42) (L := 240) rfl (by decide)
  exact ⟨B,R,hr,h₀⟩

open Polynomial in
theorem normalize {a : K} {n : ℕ} {f G : Polynomial K}
    (hp : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) P (-((↑(1:ℕ):ℤ)*↑(n*12:ℕ))))
    (ha : (border P).coeff (n*12) = u^n)
    (hb : border (focus 1 3 (n*12) P) = Polynomial.C a*f^n)
    (hm : f.Monic) (hd : f.natDegree = 12) (he : f = (Polynomial.X-Polynomial.C 0)^9*G) :
    (border (focus 1 3 (n*12) P)).coeff (n*9) = (u*G.eval 0)^n := by
  have top := (hp.initial_top (by decide)).trans ha
  change (border (focus 1 3 (n*12) P)).coeff (n*12) = _ at top
  have ht : (f^n).natDegree = n*12 := by rw [natDegree_pow,hd]
  rw [hb,Polynomial.coeff_C_mul,← ht,coeff_natDegree,(hm.pow n).leadingCoeff,mul_one] at top
  rw [hb,Polynomial.coeff_C_mul,top,he,map_zero,sub_zero,mul_pow,← pow_mul,mul_comm 9 n]
  have hv := coeff_X_pow_mul (G^n) (n*9) 0
  rw [zero_add,coeff_zero_eq_eval_zero,Polynomial.eval_pow] at hv
  rw [hv,mul_pow]

theorem twelve [CharZero K] [IsAlgClosed K] (h : Chart P Q 2 3 15 4 12)
    (hn : Parent P 2 15 3) (ha : (border P).coeff 24 = u^2)
    (hb : (border Q).coeff 36 = u^3)
    (hv : Value P Q 24 320 16 v) :
    v ≠ 0 ∧ ((∀ a, Value P (linear a*Q) 24 320 19 0) → False) := by
  obtain ⟨H,L,t,c,g,h₀,_,_⟩ := unique_split h hn (by decide)
    (show live 2 3 15 4 3 0 1 12 = [⟨1,3,33,11,9,[1]⟩] by decide +kernel) (by decide)
  have hc : Chart (focus 1 3 24 P) (focus 1 3 36 Q) 2 3 33 11 9 := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.child t c g 0 h₀ (by decide)
  have hg : Grid (focus 1 3 24 P) 1 3 (-24) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one P).zero_child t.first
  have hg' : Grid (focus 1 3 36 Q) 1 3 (-36) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one Q).zero_child t.second
  obtain ⟨hf,hd,⟨α,hα,hp⟩,⟨β,_,hq⟩⟩ := g.normalized t
  have hs := h.focus_source t c
  have hz := (GD.unit_order (g.col_ne t.bp) 0).trans h₀
  obtain ⟨G,hG,_⟩ := order_factor hf.ne_zero 0
  rw [hz] at hG
  have hit (W B R : Plane K) (hr : Piece (focus 1 3 (2*12) P) W B R 24 240) :
      (border B).rootMultiplicity 0 = 18 := by
    have he := hr.border_of_degree (by decide) (hf.pow 2)
      (by rw [Polynomial.natDegree_pow,hd]) hα hp
    rw [he,order_pow hf.ne_zero,hz]
  obtain ⟨B,R,hr,he⟩ := hv.next (by decide) t.ap t.bp t.first t.second
    (j := 35) (M := 240) rfl (by decide)
  have hj : RationalSource (focus 1 3 24 P) (focus 1 3 36 Q) 66 99 11 := by
    simpa only [pow_one,one_mul] using! hs.single.denominator (by decide : 0 < 1)
  have h₁ := hr.rational_zero (hit _ _ _ hr) (by decide) (by decide)
    (by decide : 35+2*66 < 240) hj (by decide) (by decide)
  rw [he] at h₁
  obtain ⟨hm,h₂⟩ := nine hc hg hg' (normalize (n := 2) t.first ha hp hf hd hG)
    (normalize (n := 3) t.second hb hq hf hd hG) h₁
  refine ⟨hm,fun hw => h₂ (fun a => ?_)⟩
  obtain ⟨B,R,hr,he⟩ := at_third t a (hw a)
  have hj' : RationalSource (focus 1 3 24 P) (weight a*focus 1 3 36 Q) 66 99 11 := by
    simpa only [pow_one,one_mul] using! (hs.multiple (weight a)).denominator (by decide : 0 < 1)
  have h₃ := hr.rational_zero (hit _ _ _ hr) (by decide) (by decide)
    (by decide : 42+2*66 < 240) hj' (by decide) (by decide)
  rwa [he] at h₃

end Zero

end J2.TwoTwentyFive
