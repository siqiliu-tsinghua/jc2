module

public import J2.TwoFiftyFive.Triple.Powers
public import J2.TwoFiftyFive.FifteenGate
public import J2.ClockReduction.Positive

/-! # The affine seventh-power condition at twelve normalized clock nodes -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction Poles

open scoped Classical

variable {K : Type*} [Field K] {f S : Polynomial K} {s : Finset K} {i : K} {m : K → ℕ}

theorem eval_amplitude (hf : f = ∏ i ∈ s, (X-C i)^m i) (hi : i ∈ s) :
    amplitude f (m i) i = weightProduct s id m i := by
  rw [← Finset.mul_prod_erase _ _ hi] at hf
  rw [amplitude_factor hf]
  simp [weightProduct,eval_prod]

theorem affine_powers {l : ℕ} (h : PowerMoments f 3 7 l)
    (ha : 0 < (group f 3).card)
    (hs : fibre s m 3 = group f 3) (hu : (group f 3).card ≤ l+2)
    (hf : f = ∏ i ∈ s, (X-C i)^m i) :
    ∃ a b c : K, Powers s id m a b c ∧ (num s m 3 = l+1 → b = 0) := by
  obtain ⟨c,w,hc,hw,hl,hn⟩ := h.witness (by decide)
  obtain ⟨R,hR,he⟩ := hw.interpolate (Finset.card_pos.mp ha) hn
  refine ⟨R.coeff 0,R.coeff 1,c,⟨hc,fun i hi hm => ?_⟩,?_⟩
  · have hg : i ∈ group f 3 := hs ▸ (mem_fibre.mpr ⟨hi,hm⟩ : i ∈ fibre s m 3)
    have e := hl i hg
    have ev := eval_amplitude hf hi
    rw [hm] at ev
    rw [ev,product_phase,← mul_assoc,← mul_pow,hs] at e
    have hh := he i hg
    have hr := sites_derivative id hg
    rw [id_eq] at hr
    rw [show nodes (group f 3) = sites (group f 3) id from rfl,hr] at hh
    rw [← hh] at e
    have hv := congrArg (eval i) (eq_X_add_C_of_natDegree_le_one (p := R) (by omega))
    rw [eval_add,eval_mul,eval_C,eval_X,eval_C,add_comm] at hv
    rwa [hv] at e
  intro hh
  rw [num,hs] at hh
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem column_powers (h : TripleColumn f)
    (hs : fibre s m 3 = group f 3) (hu : (group f 3).card ≤ 4)
    (hf : f = ∏ i ∈ s, (X-C i)^m i) :
    ∃ a b c : K, Powers s id m a b c ∧ (num s m 3 = 3 → b = 0) :=
  affine_powers h.law (by have := h.lower; omega) hs hu hf

variable [CharZero K] [IsAlgClosed K]

theorem column (h : TripleColumn f) :
    ∃ (s : Finset K) (m : K → ℕ) (u a b c : K), u ≠ 0 ∧ Distribution s m ∧
      Signed s id (sign m) u (C 1) ∧ Powers s id m a b c ∧ (num s m 3 = 3 → b = 0) := by
  obtain ⟨S,hS⟩ := h.clock
  have hh : 1 < S.natDegree := by
    have he : group f 3 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 3) (h.lower.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,u,hu,he,hs,ht,hf,hv⟩ := clock_input hS h.monic
    (by rw [h.degree]; decide) hh
  let m := fun i => f.rootMultiplicity i
  have hm : fibre s m 3 = group f 3 := by
    ext i
    rw [mem_fibre,mem_group (by decide : 0 < 3)]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem h.monic.ne_zero).mpr (by omega)),hi⟩⟩
  have hd : Distribution s m := by
    rw [h.degree] at he ht
    refine ⟨by omega,ht,fun i _ => h.upper i,?_,by rw [num,hm]; exact h.lower⟩
    exact Finset.card_pos.mpr ⟨0,mem_fibre.mpr
      ⟨hs ((GD.root_mem h.monic.ne_zero).mpr (by rw [h.zero]; decide)),h.zero⟩⟩
  obtain ⟨a,b,c,hp,hl⟩ := column_powers h hm (by rw [← hm]; exact hd.bounds.1) hf
  exact ⟨s,m,u,a,b,c,hu,hd,by norm_num [sign,m] at hv ⊢; exact hv,hp,hl⟩

theorem normalized (h : TripleColumn f) (A : ValuationSubring K) :
    ∃ (s : Finset K) (m : K → ℕ) (x : K → A) (u : A) (a b c : K),
      Distribution s m ∧ Configuration s x (sign m) u 11 ∧
      Powers s (A.subtype ∘ x) m a b c ∧ (num s m 3 = 3 → b = 0) := by
  obtain ⟨s,m,u,a,b,c,hu,hd,hv,hp,hl⟩ := column h
  obtain ⟨x,t,d,r,hn,he,hc⟩ := configuration A hv hu (by decide : 0 < 11) hd.count hd.weight
  obtain ⟨c',hp'⟩ := hp.affine (y := A.subtype ∘ x) t d hn he
  exact ⟨s,m,x,r,_,_,c',hd,hc,hp',fun hh => by rw [hl hh,zero_mul]⟩

end J2.TwoFiftyFive.Triple
