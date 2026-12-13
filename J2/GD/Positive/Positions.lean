module

public import J2.GD.Positive.Orbit

/-! # A single remainder test at all nonzero orbits (242) -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] {f L S κ : Polynomial K} {m n p e k : ℕ} {a b c : K}

theorem rad_monic (L : Polynomial K) : (rad L).Monic :=
  monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)

theorem rad_remainder (hl : 0 < (rad L).natDegree) :
    κ %ₘ rad L = C a ↔ rad L ∣ κ-C a := by
  rw [← modByMonic_eq_zero_iff_dvd (rad_monic L),sub_modByMonic,
    (modByMonic_eq_self_iff (rad_monic L)).mpr (degree_lt_degree
      (show (C a).natDegree < (rad L).natDegree by rwa [natDegree_C])),sub_eq_zero]

variable [IsAlgClosed K]

theorem rad_pos (hl : 0 < L.natDegree) : 0 < (rad L).natDegree := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root L (degree_ne_of_natDegree_ne hl.ne')
  have hn : L ≠ 0 := by intro hn; rw [hn,natDegree_zero] at hl; omega
  rw [rad_degree]
  exact Finset.card_pos.mpr ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)⟩

theorem orbit_evaluation (ho : Orbits f L p e) :
    (∀ z, f.IsRoot z → a*z+b*(X*expand K p κ).eval z = 0) ↔
    ∀ w, L.IsRoot w → a+b*κ.eval w = 0 := by
  constructor
  · intro h w hw
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w ho.pp
    have hn : z ≠ 0 := by
      intro he
      rw [he,zero_pow ho.pp.ne'] at hz
      rw [← hz] at hw
      exact ho.nz hw
    have hh := h z (by rw [IsRoot,ho.split,eval_mul,expand_eval,hz,
      show L.eval w = 0 from hw,mul_zero])
    rw [eval_mul,eval_X,expand_eval,hz] at hh
    exact mul_left_cancel₀ hn (by linear_combination hh)
  · intro h z hz
    rw [eval_mul,eval_X,expand_eval]
    by_cases hn : z = 0
    · rw [hn]; ring
    rw [IsRoot,ho.split,eval_mul,eval_pow,eval_X,expand_eval] at hz
    linear_combination z * h (z^p) ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn))

theorem orbit_constant (ho : Orbits f L p e) (hl : 0 < L.natDegree) (ha : a ≠ 0) :
    (∃ b : K, ∀ z, f.IsRoot z → a*z+b*(X*expand K p κ).eval z = 0) ↔
    ∃ t : K, t ≠ 0 ∧ rad L ∣ κ-C t := by
  simp only [orbit_evaluation ho]
  constructor
  · rintro ⟨b,hb⟩
    have hn : b ≠ 0 := by
      obtain ⟨w,hw⟩ := IsAlgClosed.exists_root L (degree_ne_of_natDegree_ne hl.ne')
      have hh := hb w hw
      intro he; rw [he,zero_mul,add_zero] at hh; exact ha hh
    refine ⟨-a/b,div_ne_zero (neg_ne_zero.mpr ha) hn,rad_dvd ho.ne ?_⟩
    intro w hw
    rw [IsRoot,eval_sub,eval_C,sub_eq_zero,eq_div_iff hn]
    linear_combination hb w hw
  · rintro ⟨t,ht,hd⟩
    refine ⟨-a/t,fun w hw => ?_⟩
    have hh := dvd_iff_isRoot.mp ((factor_rad ho.ne hw).trans hd)
    rw [IsRoot,eval_sub,eval_C,sub_eq_zero] at hh
    rw [hh,div_mul_cancel₀ _ ht,add_neg_cancel]

variable [CharZero K]

theorem OrbitPart.divides (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hk : 0 < k) (hm : 0 < m) (hc : c ≠ 0) :
    (∃ S, Clock m n f S c) ↔ ∃ t : K, t ≠ 0 ∧ rad L ∣ κ-C t := by
  obtain ⟨a,ha,ha'⟩ := Part.scalar h (Nat.lt_add_of_pos_right (Nat.mul_pos ho.pp hk)) hc
  rw [Part.positions h (ho.centered hp hl) hm hc ha',orbit_constant ho hl ha]

theorem OrbitPart.remainder (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hk : 0 < k) (hm : 0 < m) (hc : c ≠ 0) :
    (∃ S, Clock m n f S c) ↔ ∃ t : K, t ≠ 0 ∧ κ %ₘ rad L = C t := by
  simp only [h.divides ho hp hl hk hm hc,rad_remainder (rad_pos hl)]

theorem OrbitPart.count (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hk : 0 < k) (he : Clock m n f S c) :
    L.roots.toFinset.card ≤ k := by
  obtain ⟨t,_,ht⟩ := (h.divides ho hp hl hk he.pos he.source).mp ⟨S,he⟩
  obtain ⟨hm,hd⟩ := h.data ho.pp
  have hn := (hm.sub_of_left (degree_lt_degree (show (C t).natDegree < κ.natDegree by
    rw [natDegree_C,hd]; exact hk))).ne_zero
  have hh := natDegree_le_of_dvd ht hn
  rwa [rad_degree,natDegree_sub_C,hd] at hh

theorem OrbitPart.saturated (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hs : L.roots.toFinset.card = k)
    (hm : 0 < m) (hc : c ≠ 0) :
    (∃ S, Clock m n f S c) ↔ ∃ t : K, t ≠ 0 ∧ κ-C t = rad L := by
  have hk := rad_pos hl
  rw [rad_degree,hs] at hk
  rw [h.divides ho hp hl hk hm hc]
  obtain ⟨hn,hd⟩ := h.data ho.pp
  refine exists_congr (fun t => and_congr_right (fun _ => ⟨fun ht => ?_,fun ht => ht ▸ dvd_refl _⟩))
  apply eq_of_monic_of_dvd_of_natDegree_le (rad_monic L) _ ht
  · rw [rad_degree,hs,natDegree_sub_C,hd]
  · exact hn.sub_of_left (degree_lt_degree (by rw [natDegree_C,hd]; exact hk))

end J2.GD
