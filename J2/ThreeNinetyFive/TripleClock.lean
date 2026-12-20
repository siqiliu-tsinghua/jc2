module

public import J2.ThreeNinetyFive.TripleSeptic
import J2.TwoFiftyTwo.Triple.Law
import J2.NinetyNine.EightScale

/-! # Two possible clock ratios at a triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F L W S T : K[X]} {x y z a b c d u v J w : K}

open scoped Classical

omit [IsAlgClosed K] in
theorem color (h : Direct.Point 5 7 3 7 1 1 1 u J v) (hj : J ≠ 0) :
    v ≠ 0 ∧ ∃ t : K, (t = 1 ∨ t = 6) ∧ 32*J+35*t*u^2*v^5 = 0 := by
  obtain ⟨A,B,R,he,hd,hr,hdiv⟩ := h
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one,pow_one] at he hr hdiv
  have hl := TwoFiftyTwo.Triple.law he hj hd hr hdiv
  constructor
  · intro hv
    simp [hv,hj] at hl
  rcases hl with hl|hl
  · exact ⟨1,Or.inl rfl,by simpa using hl⟩
  exact ⟨6,Or.inr rfl,by linear_combination hl⟩

variable {f : K[X]} {p : K → K}

theorem factor (h : Clock 3 4 f S 1) (hm : L.Monic)
    (hf : f = nodes (group f 3)^3*L)
    (hM : ∀ z, L.rootMultiplicity z =
      if f.rootMultiplicity z = 3 then 0 else f.rootMultiplicity z)
    (hl : ∀ z, f.rootMultiplicity z ≠ 3 → f.rootMultiplicity z ≤ 1)
    (hc : (group f 3).card = 3) (hd : L.natDegree = 3) (hn : f.natDegree = 12) :
    ∃ W : K[X], W.natDegree = 3 ∧ Relation (nodes (group f 3)) L W = 1 := by
  have h₀ := mul_ne_zero (nodes_monic (group f 3)).ne_zero hm.ne_zero
  have hdv : nodes (group f 3)*L ∣ S := by
    apply NinetyNine.Eight.dvd_orders h₀
    intro z
    rw [rootMultiplicity_mul h₀,nodes_order,hM]
    simp only [mem_group (by decide : 0 < 3)]
    have hr : 0 < f.rootMultiplicity z → 0 < S.rootMultiplicity z :=
      fun hz => (rootMultiplicity_pos h.nonzero).mpr
        (h.at_root ((rootMultiplicity_pos h.nz).mp hz)).1
    split
    · omega
    · rename_i hz
      have := hl z hz
      omega
  obtain ⟨W,hW⟩ := hdv
  have hw : W ≠ 0 := fun e => h.nonzero (by rw [hW,e,mul_zero])
  have he : S.natDegree = 3+3+W.natDegree := by
    rw [hW,natDegree_mul h₀ hw,(nodes_monic _).natDegree_mul hm,nodes_degree,hc,hd]
  have hs := h.degree (by omega) (by omega)
  refine ⟨W,by omega,?_⟩
  have eq := h.eqn
  rw [hf,hW] at eq
  norm_num [derivative_mul,derivative_pow,map_ofNat] at eq
  apply mul_left_cancel₀ h.nz
  conv_lhs => lhs; rw [hf]
  conv_rhs => lhs; rw [hf]
  unfold Relation
  linear_combination eq

omit [IsAlgClosed K] in
theorem ratio (h : 32*J+35*b*(d^3*a)^2*v^5 = 0) (hj : J ≠ 0)
    (ha : w = v*d) (he : 5*d*a*c = 1) : c = b*(-7*w^5/(32*J))*a := by
  rw [ha]
  field_simp
  linear_combination c*h-7*b*(v*d)^5*a*he

theorem ratios (h : Direct.Witness 5 7 4 3 12 3 7 1 1 1 2 f J p)
    (hl : ∀ z, f.rootMultiplicity z ≠ 3 → f.rootMultiplicity z ≤ 1) :
    (group f 3).card = 3 ∧
    ∃ (L W : K[X]) (u : K), L.natDegree = 3 ∧ W.natDegree = 3 ∧
      Relation (nodes (group f 3)) L W = 1 ∧ u ≠ 0 ∧
      ∀ x ∈ group f 3, ∃ c, (c = u ∨ c = 6*u) ∧ W.eval x = c*L.eval x := by
  have hv (z : K) (hz : z ∈ group f 3) := color (h.point z hz) h.jn
  obtain ⟨L,hm,hf,hM⟩ := group_factor h.monic (by decide : 0 < 3)
  have hd := h.degree
  rw [hf,((nodes_monic _).pow _).natDegree_mul hm,natDegree_pow,nodes_degree] at hd
  have h₀ : L.IsRoot 0 := (rootMultiplicity_pos hm.ne_zero).mp (by
    have := h.zero
    have hu := h.small
    simp [hM,show f.rootMultiplicity 0 ≠ 3 by omega,this])
  have hl₁ : 0 < L.natDegree := by
    have hu : X ∣ L := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact h₀)
    have := natDegree_le_of_dvd hu hm.ne_zero
    rw [natDegree_X] at this
    omega
  obtain ⟨A,ha,hA⟩ := h.moments.interpolate h.nonempty (fun z hz => (hv z hz).1)
  have hc : (group f 3).card = 3 := by omega
  have hd₁ : L.natDegree = 3 := by omega
  rw [eq_C_of_natDegree_eq_zero (by omega : A.natDegree = 0)] at hA
  simp only [eval_C] at hA
  have hn : A.coeff 0 ≠ 0 := by
    obtain ⟨x,hx⟩ := h.nonempty
    rw [hA x hx]
    exact mul_ne_zero (hv x hx).1 (nodes_simple hx)
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨W,hw,he⟩ := factor hS hm hf hM hl hc hd₁ h.degree
  refine ⟨hc,L,W,-7*(A.coeff 0)^5/(32*J),hd₁,hw,he,by simp [hn,h.jn],?_⟩
  intro x hx
  obtain ⟨_,b,hb,hv'⟩ := hv x hx
  rw [nodes_amplitude hx hf] at hv'
  have hh : 5*(derivative (nodes (group f 3))).eval x*L.eval x*W.eval x = 1 := by
    have hn₁ : (nodes (group f 3)).eval x = 0 := by simp [nodes_split hx]
    simpa [Relation,hn₁] using congrArg (eval x) he
  exact ⟨_,by rcases hb with rfl|rfl <;> simp,ratio hv' h.jn (hA x hx) hh⟩

end J2.ThreeNinetyFive.Triples
