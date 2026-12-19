module

public import J2.ThreeEightyNine.Moments
public import J2.Poles.Interpolate

/-! # Recovering three triple points and the common weight from two moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

open scoped Classical

theorem point (h : Data 5 7 5 4 10 6 P Q R f J) (hs : Simple f)
    (hc : (group f 3).card ≤ 3) (hz : z ∈ group f 3) :
    ∃ v t : K, v ≠ 0 ∧ Color t ∧ 5^7*v^7*(amplitude f 3 z)^5*t = J ∧
      ∀ (g : K[X]) (w : K), g.eval z = 0 → Read P Q z (vertical g) 8 w →
        w = (derivative g).eval z*v := by
  obtain ⟨U,V,hu⟩ := terminal h.toFace ((mem_group (by decide)).mp hz)
  obtain ⟨v,t,hv,ht,he,ha⟩ := hu.form.read
  exact ⟨v,t,hv,ht,he,fun _ _ h₀ hw => hu.eighth (zero_seventh h hs hc hz) h₀ hw ha⟩

theorem balance (h : Data 5 7 5 4 10 6 P Q R f J) (hs : Simple f)
    (hc : (group f 3).card ≤ 3) (hn : (group f 3).Nonempty) :
    (group f 3).card = 3 ∧ ∃ (v t : K → K) (L : K), L ≠ 0 ∧ ∀ z ∈ group f 3,
      Color (t z) ∧ 5^7*(v z)^7*(amplitude f 3 z)^5*t z = J ∧
        v z*((derivative (nodes (group f 3))).eval z)^2 = L := by
  choose! v t hv ht he hr using fun z hz => point h hs hc (z := z) hz
  let S := group f 3
  let F := nodes S
  have hw : InitialMoments S (fun z => v z*(derivative F).eval z) 2 := by
    intro j hj
    have hd : (F*X^j).natDegree ≤ 4 := by
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow,show F.natDegree = (group f 3).card from nodes_degree _]
      omega
    have hp := test_row h hs hc ((nodes_monic S).mul (monic_X.pow j)) (.inr ⟨rfl,hd⟩)
    obtain ⟨d,hd',hh⟩ := group_sum h.toFace hs (by decide) hp
    refine Eq.trans (Finset.sum_congr rfl ?_) hd'
    intro z hz
    have hf : F.eval z = 0 := by simp [F,nodes_split hz]
    rw [hr z hz (F*X^j) (d z) (by simp [hf]) (hh z hz),derivative_mul,eval_add,
      eval_mul,eval_mul,hf,zero_mul,add_zero,eval_pow,eval_X]
    ring
  have hne (z : K) (hz : z ∈ S) := mul_ne_zero (hv z hz) (nodes_simple hz)
  obtain ⟨A,hd,hA⟩ := hw.interpolate hn hne
  change A.natDegree + 2 < (group f 3).card at hd
  rw [eq_C_of_natDegree_eq_zero (by omega : A.natDegree = 0)] at hA
  simp only [eval_C] at hA
  refine ⟨by omega,v,t,A.coeff 0,?_,fun z hz => ⟨ht z hz,he z hz,?_⟩⟩
  · obtain ⟨z,hz⟩ := hn
    rw [hA z hz]
    exact mul_ne_zero (hne z hz) (nodes_simple hz)
  · rw [hA z hz,sq,← mul_assoc]

theorem weights (h : Data 5 7 5 4 10 6 P Q R f J) (hs : Simple f)
    (hz : f.rootMultiplicity 0 = 1) (hn : (group f 3).Nonempty) :
    (group f 3).card = 3 ∧ 0 ∉ group f 3 ∧ f = nodes (group f 3)^3*X ∧
      ∃ w, ∀ z ∈ group f 3, ∃ t, Color t ∧
        t*z^5*(derivative (nodes (group f 3))).eval z = w := by
  obtain ⟨M,hm,hf,hM⟩ := group_factor h.toFace.monic (by decide : 0 < 3)
  have hd := h.toFace.degree
  rw [hf,((nodes_monic _).pow _).natDegree_mul hm,natDegree_pow,nodes_degree] at hd
  obtain ⟨hc,v,t,L,hL,ht⟩ := balance h hs (by omega) hn
  have h₀ : M.IsRoot 0 := (rootMultiplicity_pos hm.ne_zero).mp (by simp [hM,hz])
  have he : M = X := by
    have hm₀ : M.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact h₀
    simpa [hm₀] using hm.eq_X_add_C (by omega)
  subst M
  refine ⟨hc,fun h' => ?_,hf,J/(5^7*L^7),fun z hz => ⟨t z,(ht z hz).1,?_⟩⟩
  · have := (mem_group (by decide)).mp h'
    omega
  obtain ⟨_,hu,hl⟩ := ht z hz
  rw [nodes_amplitude hz hf,eval_X] at hu
  rw [eq_div_iff (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hL)),← hl,← hu]
  ring

end J2.ThreeEightyNine.Triples
