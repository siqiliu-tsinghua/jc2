module

public import J2.PowerTrace.Ratio
public import J2.Thirteen.Angle
public import J2.Path.Crossing

/-! # A pole of order two against decay of order three at the thirteenfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

private theorem signal {U V B W : Plane K} {A : K[X]} {J a : K}
    (h : Face 2 5 8 2 16 U V A J) (ha : a ≠ 0) (hz : A.rootMultiplicity a = 13)
    (h₀ : A.rootMultiplicity 0 = 3) (p : Piece (U^2) V B W 64 256) (hb : border B = border (U^2)) :
    X^9 ∣ slice W 63 ∧ (slice W 63).coeff 9 ≠ 0 := by
  have ho (b : K) : (border B).rootMultiplicity b = 2*(2*A.rootMultiplicity b) := by
    rw [hb,map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
  have hw (i : ℕ) (hi : i ≤ 9) :
      Value ((center a U)^2) (center a V) 52 256 i ((slice W 63).coeff i) := by
    have hh := p.select_rational (z := a) (k := 52) (by rw [ho,hz])
      (by decide) (by decide) (i := i) (by omega) (h.source.single.denominator (by decide)) (by
        intro b hh _
        have he := Cover.two_orders h.monic.ne_zero hh
        rw [h.degree,hz] at he
        rw [ho]
        constructor
        · omega
        interval_cases i <;> omega)
    rw [map_pow] at hh
    rw [slice_coeff]
    exact hh
  constructor
  · have ch := h.chart hz (by decide)
    obtain ⟨U',V',path,_,t⟩ := ch.forced (a := 3) (b := 5) (by decide +kernel) (by decide) rfl
    obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
    apply X_pow_dvd_iff.mpr
    intro i hi
    exact (hw i hi.le).early (by decide) t.ap t.bp (t.first.inward_power 2) t.second
      (by omega) (by decide)
  intro he
  exact Thirteen.exclude_face h ha hz h₀ (he ▸ hw 9 le_rfl)

set_option maxHeartbeats 640000 in
theorem thirteen (g : Routed P Q H z 2 5 48 16 40 16 3 1 8 2 13 ⟨40,4,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨T,w⟩ := g.centered.toNormal.horizontal_data
  have hp := w.minimal.horizontal w.left
  have hq := w.minimal.horizontal_right w.right
  have h₂ := hp.bound.pow 2
  rw [← Nat.cast_mul] at h₂
  obtain ⟨n,R,hr⟩ := fraction h₂ (by decide) (hq.bound.pow 1)
  have hn := hp.bound.slice_pow 2
  have hd := hn.trans_ne (pow_ne_zero 2 w.top_orders.1)
  obtain ⟨U,V,B,W,J,hf,hw,hb,he⟩ := h.ratio_piece hp (by decide) (e := 11) rfl
    (N := 256) (by decide) hr
  rw [pow_one] at hw
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 3 := by
    obtain ⟨L,κ,hL,hz⟩ := h.positions
    have hc := h.corners hL hz
    rw [show (Sieve.Edge.mk 40 16 3 1 8 2 13).corners 2 5 = [(1,[13])] by
      decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
    have ht := h.column_positions hL
    rw [ht.split,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
        ((expand_ne_zero ht.pp).mpr ht.ne)),order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
        rootMultiplicity_eq_zero (by simp [IsRoot,expand_eq_comp_X_pow,ht.nz]),add_zero,
        ← masses_total,hc.2]
    rfl
  obtain ⟨ht,hc⟩ := signal hf ha (ho a rfl) hz hw hb
  obtain ⟨hu,hv⟩ := he.ramified_order (by decide) (mul_ne_zero (pow_ne_zero n hd) hd)
    (i := 9) (by decide) ht hc
  have := w.single_ratio (w.only_center g.centered (by decide)) (by decide) (by decide)
    hr (pow_ne_zero n hd) hu (k := 2) (by omega) (L := 3) (by decide) (by decide)
  omega

end J2.ThreeTwentyThree
