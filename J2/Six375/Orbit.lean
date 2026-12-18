module

public import J2.EighthRoot360.Terminal
public import J2.OneThirtyTwo.TwoOrbits

/-! # Two cubic orbits at slope eleven quarters in the child chart -/

@[expose] public section
noncomputable section
namespace J2.Six375
open Polynomial Residue Poles
open scoped Classical

open OneThirtyTwo (cluster three_squares first_term)
variable {K : Type*} [Field K] [CharZero K] {P Q B W : Plane K}
  {z u v a b J t : K}

theorem terminal [IsAlgClosed K] (h : Chart P Q 4 5 3 5 1)
    (hj : localJac 12 15 P Q = MvPolynomial.C J*x K^22)
    (hv : Value Q (P^2) 5 128 11 t) :
    20*t^2*(border Q).coeff 5^3 = 9*(border P).coeff 4^3*J := by
  obtain ⟨U,V,path,h',s⟩ := h.forced (a := 11) (b := 4)
    (by decide +kernel) (by decide) (by decide)
  have he := s.end_eqn (D := 3) (d := 1) (path.keep hj) (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree s.ap s.bp s.first
  have hb := h'.second.column_degree s.ap s.bp s.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.power_path (by decide) path).power_leading
    (by decide) s.ap s.bp s.second s.first (by decide) (by decide) hb
  rw [← path.border_eq.1,← path.border_eq.2]
  change 20*t^2*(border V).coeff (5*1)^3 = 9*(border U).coeff (4*1)^3*J
  rw [← s.first.initial_top s.bp,← s.second.initial_top s.bp]
  apply EighthRoot360.leading_square ha hb _ _ _ hd hr hdv
  · intro i h₀ h₄
    by_cases hi : 4 < i
    · exact coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi)
    exact s.first.initial_gap s.coprime (by omega) (by omega)
  · intro i h₁ h₅
    by_cases hi : 5 < i
    · exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
    exact s.second.initial_gap s.coprime (by omega) (by omega)
  · norm_num at he
    rw [map_mul]
    exact he

theorem contribution [IsAlgClosed K] (hu : u ≠ 0) (huv : u ≠ v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hp : border P = C a*(cluster u*cluster v)^4)
    (hq : border Q = C b*(cluster u*cluster v)^5)
    (hj : localJac 12 15 P Q = MvPolynomial.C J*x K^22)
    (hz : (cluster u).IsRoot z)
    (ht : Value (center z Q) (center z (P^2)) 5 128 11 t) :
    t^2*(60*b^3*u^2*(u-v)^3) = a^3*J := by
  have hz' : z^3 = u := by simpa [cluster,IsRoot,sub_eq_zero] using hz
  have hn : z ≠ 0 := by intro he; rw [he] at hz'; exact hu (by rw [← hz']; norm_num)
  let g := (X^2+C z*X+C (z^2))*cluster v
  have hg : g.eval z = 3*z^2*(u-v) := by
    simp only [g,cluster,eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_sub,hz']
    ring
  have hgn : g.eval z ≠ 0 := hg.trans_ne
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (sub_ne_zero.mpr huv))
  have hf : cluster u*cluster v = (X-C z)*g := by
    unfold g
    rw [← mul_assoc]
    congr 1
    rw [cluster,← hz',map_pow,map_pow]
    ring
  rw [hf] at hp hq
  obtain ⟨p,h₃⟩ := first_term ha hgn hp
  obtain ⟨q,h₄⟩ := first_term hb hgn hq
  have he : localJac 12 15 (center z P) (center z Q) = MvPolynomial.C J*x K^22 := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have hc : Chart (center z P) (center z Q) 4 5 3 5 1 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,p,q,J,hJ,he⟩
  rw [map_pow] at ht
  have hs := terminal hc he ht
  rw [h₃,h₄] at hs
  have hcube : g.eval z^3 = 27*u^2*(u-v)^3 := by rw [hg,← hz']; ring
  apply mul_left_cancel₀ (pow_ne_zero 12 hgn)
  linear_combination (1/9)*hs - (20/9)*t^2*b^3*g.eval z^12*hcube

theorem orbit [IsAlgClosed K] (hu : u ≠ 0) (huv : u ≠ v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hp : border P = C a*(cluster u*cluster v)^4)
    (hq : border Q = C b*(cluster u*cluster v)^5)
    (hj : localJac 12 15 P Q = MvPolynomial.C J*x K^22)
    (h : Piece Q (P^2) B W 15 128) (hf : border B = cluster u^5) :
    ∃ j : K, (j = 1 ∨ j = 9) ∧
      entry W 11 14^2*(60*b^3*u^2*(u-v)^3) = j*(a^3*J) := by
  have hm : (cluster u).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (cluster u).natDegree = 3 := natDegree_X_pow_sub_C
  have hs : (cluster u).Separable := separable_X_pow_sub_C u (by norm_num) hu
  obtain ⟨l,hl,he,hw⟩ :=
    h.sum_roots (r := 5) (k := 3) hf hm hd hs (by decide) (by decide) (by decide : 11 < 128)
  obtain ⟨p,q,r,rfl⟩ := List.length_eq_three.mp hl
  have H (t : K) (ht : t ∈ [p,q,r]) : t^2*(60*b^3*u^2*(u-v)^3) = a^3*J := by
    obtain ⟨z,hz,hv⟩ := hw _ ht
    exact contribution hu huv ha hb hJ hp hq hj hz hv
  norm_num at he
  rw [he]
  have hn : 60*b^3*u^2*(u-v)^3 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb))
      (pow_ne_zero _ hu)) (pow_ne_zero _ (sub_ne_zero.mpr huv))
  exact three_squares hn (H p (by simp)) (H q (by simp)) (H r (by simp))

end J2.Six375
