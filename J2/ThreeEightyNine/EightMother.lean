module

public import J2.ThreeEightyNine.EightPositive
public import J2.Eight351.Factors

/-! # The monic cubic, nonic and decic on the positive face -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue ClockReduction

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical
open Eight351.Reduction Eightfold.Mother
open TwoFiftyFive.Triple (part part_degree part_monic num)

omit [CharZero K] [IsAlgClosed K] in
private theorem factor {s : Finset K} {m : K → ℕ} (he : Each s m) :
    (∏ i ∈ s, (X-C i)^m i) = (part s id m 8)^8*part s id m 1 := by
  have hf (k : ℕ) : fibre s m k = s.filter (fun i => m i = k) := by
    ext i
    rw [Finset.mem_filter,mem_fibre]
  unfold part sites
  rw [hf,hf,Finset.prod_filter,Finset.prod_filter,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rcases he i hi with h|h|h <;> simp [h]

structure Mother (f F L W : K[X]) (r : K) : Prop where
  roots : F = sites (group f 8) id
  prod : f = F^8 * L
  cubic : F.Monic
  light : L.Monic
  other : W.Monic
  three : F.natDegree = 3
  nine : L.natDegree = 9
  ten : W.natDegree = 10
  ne : r ≠ 0
  eqn : clockOp F L W = C r
  angles : ∃ c, ∀ i ∈ group f 8, ∃ k, TripleClock.label k ∧
    k*((derivative F).eval i)^3*(L.eval i)^2 = c

theorem Three.mother_sites (g : Three P Q R T f J p n) :
    ∃ (s : Finset K) (m : K → ℕ) (r : K), s.card = 22 ∧ Each s m ∧
      num s m 0 = 10 ∧ num s m 1 = 9 ∧ fibre s m 8 = group f 8 ∧
      Signed s id (sign m) r (C 1) ∧
      Mother f (part s id m 8) (part s id m 1) (part s id m 0) r := by
  obtain ⟨s,m,r,hr,hs,he,h0,h1,h8,hf,hw,c,hc⟩ := g.positive
  have hn := hw.numerator_eq (Set.injOn_id _) (by omega)
  have h₈ : num s m 8 = 3 := by rw [num,h8,g.sites]
  refine ⟨s,m,r,hs,he,h0,h1,h8,hw,?_,hf.trans (factor he),
    part_monic ..,part_monic ..,part_monic ..,(part_degree ..).trans h₈,
    (part_degree ..).trans h1,(part_degree ..).trans h0,hr,
    (factored id he).2.symm.trans hn,c,?_⟩
  · rw [part,h8]
  intro i hi
  rw [← h8,mem_fibre] at hi
  obtain ⟨k,hk,hv⟩ := hc i hi.1 hi.2
  rw [phase_at he id hi.1 hi.2,← mul_assoc] at hv
  exact ⟨k,hk,hv⟩

theorem Three.mother (g : Three P Q R T f J p n) :
    ∃ F L W r, Mother f F L W r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := g.mother_sites
  exact ⟨_,_,_,_,h⟩

namespace Mother

variable {F L W : K[X]} {r i : K}

omit [CharZero K] [IsAlgClosed K] in
theorem at_root (h : Mother f F L W r) (hi : i ∈ group f 8) :
    13*(derivative F).eval i*L.eval i*W.eval i = r := by
  have hz : F.eval i = 0 := by rw [h.roots]; exact sites_eval id hi
  have he := congrArg (eval i) h.eqn
  simpa [clockOp,hz] using he

omit [IsAlgClosed K] in
theorem squares (h : Mother f F L W r) (ht : (group f 8).card = 3) :
    ∃ d ≠ (0:K), ∀ i ∈ group f 8, ∃ k, TripleClock.label k ∧
      d*(W.eval i)^2 = k*(derivative F).eval i := by
  obtain ⟨c,hc⟩ := h.angles
  have he (i : K) (hi : i ∈ group f 8) :
      ∃ k, TripleClock.label k ∧ (13^2*c/r^2)*(W.eval i)^2 = k*(derivative F).eval i := by
    obtain ⟨k,hk,hk'⟩ := hc i hi
    refine ⟨k,hk,?_⟩
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ h.ne),← hk',← h.at_root hi]
    ring
  refine ⟨_,?_,he⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (group f 8).card)
  obtain ⟨k,hk,hk'⟩ := he i hi
  have hd : (derivative F).eval i ≠ 0 := by
    intro hu
    have hv := h.at_root hi
    rw [hu,mul_zero,zero_mul,zero_mul] at hv
    exact h.ne hv.symm
  intro hu
  rw [hu,zero_mul] at hk'
  have : k = 0 := (mul_eq_zero.mp hk'.symm).resolve_right hd
  norm_num [TripleClock.label,this] at hk

end Mother

end J2.ThreeEightyNine.Eights
