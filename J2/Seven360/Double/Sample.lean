module

public import J2.Seven360.Double.Values
public import J2.Seven360.Double.Resample

/-! # Exact pole coefficients at each twelvefold site -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors RationalMinors

theorem sample (h : Horizontal P Q T 2 3 100 20) (ht : (row T).rootMultiplicity z = 12)
    (p : Rows P Q 40 6 A L') (ha : A ≠ 0) :
    ∃ d u a L, 24 ≤ d ∧ u ≠ 0 ∧ At d ((A*slice P 40).comp (X+C z)) u ∧ Values a L ∧
      ∀ j ≤ 12, At (d-pole j) ((L' j).comp (X+C z)) (u*(L j).coeff (phase j)) := by
  obtain ⟨hp,hq,hy,hb,a,hs⟩ := finite_chart h ht
  have hd : A*slice P 40 ≠ 0 := mul_ne_zero ha h.top_orders.1
  let d := (A*slice P 40).rootMultiplicity z
  have h₀ : 24 ≤ d := by
    unfold d
    rw [rootMultiplicity_mul hd,h.top_orders.2.2 z,ht];omega
  obtain ⟨t,B,M,t',hd',hl⟩ := (p.translate z).change (by decide) hp hq
  rw [slice_translateX,← mul_comp] at hd'
  obtain ⟨hu,hmin⟩ := lowest hd z
  let u := ((A*slice P 40).comp (X+C z)).coeff d
  obtain ⟨hn,he⟩ := hd'.trailing (by decide) hu (fun l hh => by
    have := hmin l hh;omega)
  let U := reindex (dir (-3) 2) 8 1 (translateX z P)
  let k := (B*slice U 40).natTrailingDegree
  have he' : 3*(d:ℤ)+t = k := by
    unfold d k U;omega
  have hAt : At k (B*slice U 40) u := by
    have hh := spot (show X^k ∣ B*slice U 40 from dvd_of_xt le_rfl)
    rw [transport hd' (i := d) (by decide) (by omega)] at hh
    exact hh
  obtain ⟨D,L,g,hD,hL⟩ := t'.jet hy (by decide) hb (by omega : 0 < k+23)
  have hv := hs.values (by omega) g hD hb
  have hv' : X^d ∣ (A*slice P 40).comp (X+C z) := by
    unfold d;rw [rootMultiplicity_eq_natTrailingDegree]; exact dvd_of_xt le_rfl
  refine ⟨d,u,a,L,h₀,hu,spot hv',hv,fun j hj => ?_⟩
  exact resample (hl j hj) hu hAt he' hj h₀ (hv.vanish j hj) (by omega : k+8 ≤ k+23) (hL j hj)

end Double

end J2.Seven360
