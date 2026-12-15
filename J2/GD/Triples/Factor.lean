module

public import J2.GD.Jet.Nodes
public import J2.GD.Positive.Positions

/-! # Separating the triple roots of a clock with only simple and triple roots -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] {f S A H L : Polynomial K} {xs : List K} {c : K}

def core (xs : List K) : Polynomial K := (xs.map (fun a => X-C a)).prod

theorem monic (xs : List K) : (core xs).Monic := by
  induction xs with
  | nil => exact monic_one
  | cons a xs ih => exact (monic_X_sub_C a).mul ih

theorem degree (xs : List K) : (core xs).natDegree = xs.length := by
  induction xs with
  | nil => simp [core]
  | cons a xs ih =>
    rw [show core (a::xs) = (X-C a)*core xs from rfl,
      (monic_X_sub_C a).natDegree_mul (monic xs),natDegree_X_sub_C,ih,List.length_cons,add_comm]

/-- Split off every root of the common multiplicity, leaving only simple factors. -/
theorem split_uniform [IsAlgClosed K] {n : ℕ} (hf : f.Monic) (hn : xs.Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = n+1)
    (hy : ∀ z ∉ xs, f.rootMultiplicity z ≤ 1) :
    ∃ H, H.Monic ∧ f = core xs ^ (n+1) * H ∧ rad f = core xs * H := by
  have hs : xs.toFinset ⊆ f.roots.toFinset := by
    intro z hz
    rw [root_mem hf.ne_zero,hx _ (List.mem_toFinset.mp hz)]
    exact Nat.succ_pos _
  have hc : core xs = ∏ z ∈ xs.toFinset, (X-C z) :=
    (List.prod_toFinset _ hn).symm
  have hh : core xs ∣ rad f := by
    rw [hc,rad]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  obtain ⟨H,hH⟩ := hh
  have he := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  rw [Finset.prod_multiset_map_count] at he
  simp only [count_roots] at he
  have ht : f = core xs^n * rad f := by
    have ht : core xs^n = ∏ z ∈ f.roots.toFinset, (X-C z)^(f.rootMultiplicity z-1) := by
      rw [hc,← Finset.prod_pow,← Finset.prod_subset hs (f := fun z => (X-C z)^(f.rootMultiplicity z-1))
        (by intro z _ hz; rw [Nat.sub_eq_zero_of_le (hy _ (by simpa using hz)),pow_zero])]
      apply Finset.prod_congr rfl
      intro z hz
      rw [hx _ (List.mem_toFinset.mp hz),Nat.add_sub_cancel]
    rw [ht,rad,← Finset.prod_mul_distrib]
    refine he.trans (Finset.prod_congr rfl ?_)
    intro z hz
    rw [← pow_succ,Nat.sub_add_cancel ((root_mem hf.ne_zero).mp hz)]
  refine ⟨H,(monic xs).of_mul_monic_left (hH ▸ rad_monic f),?_,hH⟩
  rw [ht,hH,pow_succ]
  ring

theorem split [IsAlgClosed K] (hf : f.Monic) (hn : xs.Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = 3)
    (hy : ∀ z ∉ xs, f.rootMultiplicity z ≤ 1) :
    ∃ H, H.Monic ∧ f = core xs ^ 3 * H ∧ rad f = core xs * H :=
  split_uniform (n := 2) hf hn hx hy

/-- The clock equation with its forced common factors cancelled. -/
def Relation (A H L : Polynomial K) (c : K) : Prop :=
  5 * derivative A * H * L - A * derivative H * L - 4 * A * H * derivative L = C c

theorem relation (h : Clock 3 4 (A^3 * H) (A * H * L) c) : Relation A H L c := by
  have he := h.eqn
  rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  unfold Relation
  apply mul_left_cancel₀ h.nz
  linear_combination he

theorem Relation.value (h : Relation A H L c) {z : K} (hz : A.IsRoot z) :
    5 * (derivative A).eval z * H.eval z * L.eval z = c := by
  have he := congrArg (eval z) h
  simpa only [eval_sub,eval_mul,eval_ofNat,eval_C,show A.eval z = 0 from hz,
    mul_zero,zero_mul,sub_zero] using he

theorem reduce [CharZero K] [IsAlgClosed K] (h : Clock 3 4 f S 1)
    (hf : f.Monic) (hd : f.natDegree = 12) (hn : xs.Nodup)
    (hx : ∀ z ∈ xs, f.rootMultiplicity z = 3) (hy : ∀ z ∉ xs, f.rootMultiplicity z ≤ 1) :
    ∃ H L : Polynomial K, ∃ b : K, H.Monic ∧ L.Monic ∧ H.natDegree + 3*xs.length = 12 ∧
      L.natDegree + 3 = 2*xs.length ∧ f = core xs ^ 3 * H ∧
      b ≠ 0 ∧ Relation (core xs) H L b := by
  obtain ⟨H,hm,hf',hr⟩ := split hf hn hx hy
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  rw [hr] at hs
  obtain ⟨L,hL⟩ := hs
  have hLm := ((monic xs).mul hm).of_mul_monic_left
    (show (core xs * H * L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  have ht := hd
  rw [hf',((monic xs).pow 3).natDegree_mul hm,natDegree_pow,degree] at ht
  rw [hL] at hh
  have hs' : 1 < (core xs * H * L).natDegree := by
    rw [((monic xs).mul hm).natDegree_mul hLm,(monic xs).natDegree_mul hm,degree]
    omega
  have h₉ := hh.degree (by omega) hs'
  rw [((monic xs).mul hm).natDegree_mul hLm,(monic xs).natDegree_mul hm,degree] at h₉
  refine ⟨H,L,_,hm,hLm,by omega,by omega,hf',hh.source,?_⟩
  rw [hf'] at hh
  exact relation hh

theorem Relation.gap [CharZero K] (h : Relation A H L c) (hc : c ≠ 0)
    (ha : A.Monic) (hh : H.Monic) (hl : L.Monic)
    (he : H.natDegree + 3*A.natDegree = 12) (hg : L.natDegree + 3 = 2*A.natDegree) :
    (A^5 - H*L^4).natDegree + 8 = 5*A.natDegree := by
  have hm := (ha.pow 3).mul hh
  have hn := (ha.mul hh).mul hl
  have hs : Clock 3 4 (A^3 * H) (A * H * L) c := by
    refine ⟨by decide,by decide,hm.ne_zero,hc,?_⟩
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul]
    norm_num [map_ofNat]
    unfold Relation at h
    linear_combination (A^3*H)*h
  have h₉ : (A*H*L).natDegree = 9 := by
    rw [(ha.mul hh).natDegree_mul hl,ha.natDegree_mul hh]
    omega
  obtain ⟨ne,deg⟩ := hs.gap_degree hm hn (by rw [(ha.pow 3).natDegree_mul hh,natDegree_pow]; omega)
    (by omega)
  rw [h₉,show (A*H*L)^4 - (A^3*H)^3 = -(A^4 * H^3 * (A^5-H*L^4)) by ring] at deg
  have hn' : A^5 - H*L^4 ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero,neg_zero,natDegree_zero] at deg
    contradiction
  rw [natDegree_neg,natDegree_mul ((ha.pow 4).mul (hh.pow 3)).ne_zero hn',
    (ha.pow 4).natDegree_mul (hh.pow 3),natDegree_pow,natDegree_pow] at deg
  omega

end J2.GD.Triples
