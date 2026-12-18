module

public import J2.Seven348.Cleared.Local
public import J2.Moment.ModelCharts

/-! # Clearing the denominator without requiring a monic outer row -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348.Cleared
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

structure Sites (b : ℕ) (P Q : Plane K) (f : K[X]) (J : K) (s : Finset K) (M : K[X]) : Prop
    extends Face 2 3 4 3 b P Q f J where
  size : 0 < b
  order : ∀ z ∈ s, f.rootMultiplicity z = 7
  light : ∀ z ∉ s, f.rootMultiplicity z ≤ 1
  top : M.Monic
  factor : f = nodes s^7*M
  unit : ∀ z ∈ s, M.eval z ≠ 0

omit [CharZero K] in
theorem sites (h : Face 2 3 4 3 b P Q f J) (hb : 0 < b)
    (ho : ∀ z ∈ s, f.rootMultiplicity z = 7)
    (hl : ∀ z ∉ s, f.rootMultiplicity z ≤ 1) : ∃ M, Sites b P Q f J s M := by
  have hs : group f 7 = s := by
    ext z
    rw [mem_group (by decide : 0 < 7)]
    exact ⟨fun he => by by_contra hn; have := hl _ hn; omega,ho z⟩
  obtain ⟨M,hm,hf,hn⟩ := group_factor h.monic (by decide : 0 < 7)
  rw [hs] at hf
  refine ⟨M,h,hb,ho,hl,hm,hf,?_⟩
  intro z hz he
  have hh := (rootMultiplicity_pos hm.ne_zero).mpr he
  rw [hn,ite_eq_left (ho _ hz)] at hh
  omega

theorem Sites.tie (h : Sites b P Q f J s M) (hz : z ∈ s) :
    Tie (center z P) (center z Q) 2 3 7 1 2 :=
  HundredEight.seven_chart (h.chart (h.order _ hz) (by decide))

omit [CharZero K] [IsAlgClosed K] in
theorem Sites.monic_zero (h : Sites b P Q f J s M) :
    (slice P (2*b)).eval 0 = 1 := by
  rw [slice_border,h.first,← show (f^2).natDegree = 2*b by rw [natDegree_pow,h.degree],
    coeff_natDegree]
  exact (h.monic.pow _).leadingCoeff

structure Grid (P Q Z : Plane K) (s : Finset K) : Prop where
  cap : Bound (axis 0) Z 7
  relation : x K^8 ∣ den s*Q-P*Z

open Moment

theorem Sites.prepared (h : Sites b P Q f J s M)
    (prep : Prepared P W U V (2*b) n) (hn : 2*b+52 ≤ n) (L : Plane K) :
    Quiet W (U*(den s*(L*Q))) (2*b) 8 := by
  have := h.size
  rw [← mul_assoc (den s)]
  apply prep.charts (r := 28) (u := 1) (v := 2) (by omega) (by omega)
    (by decide) (by decide) (h.source.multiple _)
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hz : z ∈ s
  · left
    rw [h.order _ hz] at ht
    subst k
    refine ⟨(h.tie hz).first,?_,fun i hi => by omega⟩
    rw [map_mul,map_mul]
    have hu : Bound (inward 1 2) (center z L) 0 := by
      intro a _
      rw [wt_inward]
      omega
    exact (((den_weight hz).mul hu).mul (h.tie hz).second).mono (by decide)
  have := h.light _ hz
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

theorem Sites.clear (h : Sites b P Q f J s M) : ∃ Z, Grid P Q Z s := by
  have := h.size
  obtain ⟨W,U,V,p⟩ := preparation (by rw [h.first]; exact h.monic.pow 2)
    (show (border P).natDegree = 2*b by rw [h.first,natDegree_pow,h.degree]) (by omega)
    (by omega : 0 < 2*b+52)
  have hw := h.prepared p le_rfl 1
  rw [one_mul] at hw
  obtain ⟨Z,hZ,h₁⟩ := p.clear (l := 8) (by omega) (by omega) hw
  exact ⟨Z,hZ,h₁⟩

theorem Sites.bounded (h : Sites b P Q f J s M) (hp : Bound (axis 1) P (↑(2*b:ℕ)))
    (hq : Bound (axis 1) Q (↑(3*b:ℕ))) (hn : 7*s.card = n) :
    ∃ Z, Grid P Q Z s ∧ Box Z 7 (n+b) := by
  have := h.size
  obtain ⟨W,u,p⟩ := model hp h.monic_zero (2*b+52)
  have hw := h.prepared (p.prepared (by omega)) le_rfl 1
  rw [one_mul] at hw
  obtain ⟨Z,hY,hX,hZ⟩ := p.clear (l := 8) (by omega) (by omega) ((den_monic hn).bound.mul hq) hw
  exact ⟨Z,⟨hX,hZ⟩,hX,hY.mono (by omega)⟩

end J2.Seven360
