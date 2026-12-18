module

public import J2.Twenty345.Reverse.Fifth

/-! # Three selected rows keep a pole of mass twenty intact up to zero height -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}

omit [CharZero K] in
theorem full {G : K[X]} (hd : G.natDegree = 20)
    (h : ∀ z, 20 ∣ 3*G.rootMultiplicity z) :
    ∃ z : K, G.rootMultiplicity z = 20 := by
  have hn : G ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < G.natDegree)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root G (by
    rw [degree_eq_natDegree hn,hd];simp)
  have hp := (rootMultiplicity_pos hn).mpr hz
  have hl := order_le_degree G z
  have := h z
  exact ⟨z,by omega⟩

def size (k : ℕ) := 6000+30*k

structure Tight (P Q B : Plane K) (k : ℕ) : Prop where
  height : k ≤ 5
  witness : ∃ (c : ℤ) (M : ℕ → K[X]) (i : ℕ) (I H : Fin 3 → ℕ), c ≤ 0 ∧
    Source P Q (20*k) 690 c ∧ Minors.Table P Q B 20 (size k) 5 M ∧
    (∀ r, I r ≤ 5) ∧ (∀ r, H r ≤ 5) ∧ i+51*k ≤ 2070 ∧ (block M I H).det.coeff i ≠ 0

namespace Tight
variable (h : Tight P Q B k)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem centered (z : K) : Tight (center z P) (center z Q) (center z B) k := by
  obtain ⟨c,M,i,I,H,hc,hs,t,ha,hb,hi,he⟩ := h.witness
  obtain ⟨R,S,hr,hs',hh⟩ := Minors.translate ha hb he z
  exact ⟨h.height,c,_,i,R,S,hc,hs.centered z,t.centered (by decide) z,hr,hs',hi,hh⟩

theorem root (hk : 0 < k) : ∃ z : K, border B = (X-C z)^20 := by
  obtain ⟨c,M,i,I,H,hc,hs,t,ha,hb,hi,he⟩ := h.witness
  have := h.height
  have hh := t.allocation (MomentOrder.ratio_of_source hs) (by omega)
    (by unfold size;omega) ha hb he (by omega) (by omega)
  obtain ⟨_,p,_⟩ := t 0 (by decide)
  obtain ⟨z,hz⟩ := full p.monic.border_degree hh
  refine ⟨z,eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C z).pow _) p.monic.border_monic
    ?_ (by rw [p.monic.border_degree,natDegree_pow,natDegree_X_sub_C])⟩
  simpa [hz] using pow_rootMultiplicity_dvd (border B) z

theorem ordinary (hk : 0 < k) (ho : border B = X^20) :
    Bound (inward 1 1) P (-20) := by
  obtain ⟨c,M,i,I,H,hc,hs,t,ha,hb,hi,he⟩ := h.witness
  have := h.height
  obtain ⟨_,p,_⟩ := t 0 (by decide)
  have hp := p.starts (by decide) ho (by unfold size;omega)
  obtain ⟨a,b,hu,hv,hl,hw,ht⟩ := slope hp (by decide) (by omega : 0 < 20*k)
  suffices b ≤ a by
    simpa using weaken hw hv (u := 1) (v := 1) (by omega)
  rcases hl.eq_or_lt with e|e
  · have := Nat.mul_le_mul_left b (by omega : 20 ≤ 20*k)
    omega
  obtain ⟨hco,hwi⟩ := ht e
  have hm := t.allocation_at (by decide) ho (MomentOrder.ratio_of_source hs)
    (by omega) (by unfold size;omega) ha hb he (by omega) hu hv e hw
  have hd := hp.column_degree hu hv hw
  rw [hw.border_reindex] at hd
  obtain ⟨z,hz⟩ := full hd hm
  rw [integer_of_full hp (by decide) hu hv hco hwi hw (z := z) (by rw [hw.border_reindex];exact hz)]
  exact hu

end Tight

end J2.Twenty345.Reverse
