module

public import J2.AxisEight.Parameter

/-! # Choosing the output of lower derivative order at each pole -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

variable [CharZero K]

/-- At a triple derivative root both cubic rows must vanish, including
that of the quartic output. The latter uses the fifth Jacobian row. -/
theorem Straight.third_zero (h : Straight P Q J) (hk : k ≠ 0)
    (hp : coeffX P 1 = C k*speed P) (hm : 3 ≤ (speed P).rootMultiplicity z) :
    (coeffX P 3).eval z = 0 ∧ (coeffX Q 3).eval z = 0 := by
  obtain ⟨he,ha⟩ := h.bound hk hp z
  have ha' : (coeffX P 3).IsRoot z := (rootMultiplicity_pos h.an).mp (by omega)
  have hv := h.simple z
  have ht : ¬ (derivative (coeffX P 3)).IsRoot z :=
    fun hu => hv.not_gt ((one_lt_rootMultiplicity_iff_isRoot h.an).mpr ⟨ha',hu⟩)
  obtain ⟨he',he''⟩ := (one_lt_rootMultiplicity_iff_isRoot h.en).mp
    (show 1 < (coeffX P 2).rootMultiplicity z by omega)
  have hh := congrArg (eval z) h.high.first
  unfold IsRoot at ha' he' he'' ht
  refine ⟨ha',?_⟩
  simpa [variation,br,ha',he',he'',ht] using hh

theorem Straight.pole (h : Straight P Q J) (hk : k ≠ 0) (hp : coeffX P 1 = C k*speed P)
    (hc : c ≠ 0) (he : Principal (speed P) (offset P k) z c) :
    ∃ r : K, quintic r = 0 ∧ 3*c = k^2*r^2 := by
  let m := min ((speed P).rootMultiplicity z) ((speed Q).rootMultiplicity z)
  have h₁ : m ≤ (speed P).rootMultiplicity z := min_le_left ..
  have h₂ : m ≤ (speed Q).rootMultiplicity z := min_le_right ..
  have hm : m ≤ 3 := by
    have := (h.bound hk hp z).2
    have := h.simple z
    omega
  obtain ⟨hq,hg⟩ := h.next hp
  have pt : Point P z k c m := ⟨h₁,hm,fun hu =>
    (h.third_zero hk hp (show 3 ≤ (speed P).rootMultiplicity z by omega)).1,hp,he⟩
  have qt : Point Q z k c m := ⟨h₂,hm,fun hu =>
    (h.third_zero hk hp (show 3 ≤ (speed P).rootMultiplicity z by omega)).2,hq,
    he.transfer h.sn hg⟩
  have hP := h.wp.mono (by decide : (3:ℤ) ≤ 4)
  rcases le_total ((speed P).rootMultiplicity z) ((speed Q).rootMultiplicity z) with hl|hl
  · exact pole_case pt qt hP h.wq (min_eq_left hl).symm h.sn hk hc h.source h.jne
  have hj : jac Q P = MvPolynomial.C (-J)*x K^6 := by
    rw [jac_swap,h.source,map_neg,neg_mul]
  exact pole_case qt pt h.wq hP (min_eq_right hl).symm h.sqn hk hc hj (neg_ne_zero.mpr h.jne)

theorem Straight.spectrum [IsAlgClosed K] (h : Straight P Q J) :
    ∃ (S : Finset K) (r : K → K), S.card ≤ 26 ∧
      (∀ z ∈ S, quintic (r z) = 0) ∧ ∑ z ∈ S, r z^2 = -12 := by
  classical
  obtain ⟨k,hk,hp⟩ := h.ratio
  have hx (z : K) := principal_exists h.sn (h.offset_bound hk hp z)
  choose c hc using hx
  let T := (speed P).roots.toFinset
  have hz (z : K) : z ∈ T ↔ (speed P).eval z = 0 :=
    Multiset.mem_toFinset.trans (mem_roots h.sn)
  obtain ⟨hi,he⟩ := h.infinity hp
  have ht : ∑ z ∈ T, c z = -4*k^2 := by
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr h.sn)
    rw [← principal_sum (n := 25) h.ds hi hz (fun z _ => hc z),he]
  let S := T.filter (fun z => c z ≠ 0)
  have hs : S ⊆ T := Finset.filter_subset _ _
  have hv : ∑ z ∈ S, c z = -4*k^2 := by
    refine Eq.trans (Finset.sum_subset hs (fun z h₁ h₂ => ?_)) ht
    by_contra hn
    exact h₂ (Finset.mem_filter.mpr ⟨h₁,hn⟩)
  have hr (z : K) (h' : z ∈ S) := h.pole hk hp (Finset.mem_filter.mp h').2 (hc z)
  choose! r hr using hr
  refine ⟨S,r,?_,fun z h' => (hr z h').1,?_⟩
  · have hu : T.card ≤ (speed P).natDegree :=
      (Multiset.toFinset_card_le _).trans (card_roots' _)
    rw [h.ds] at hu
    exact (Finset.card_le_card hs).trans hu
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  calc
    _ = ∑ z ∈ S, k^2*r z^2 := Finset.mul_sum ..
    _ = ∑ z ∈ S, 3*c z := Finset.sum_congr rfl (fun z h' => (hr z h').2.symm)
    _ = _ := by rw [← Finset.mul_sum,hv];ring

end J2.AxisEight
