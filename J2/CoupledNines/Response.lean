module

public import J2.CoupledNines.Fifth
public import J2.CoupledNines.Source

/-! # The common row determines the fivefold amplitude on a fourfold cover -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

variable [CharZero K] [IsAlgClosed K] {E : ℕ → Plane K → Plane K → Plane K}

theorem response (h : Face 2 3 12 3 24 P Q f J) (hz : f.rootMultiplicity z = 9)
    (hi : Index 2 3 12 57 P Q f 32) (e : CommonRow.Expansion 2 3 E)
    (ht : First (E 12 P Q) 32 g) (hl : Law 12 72 57 f 32 g)
    (hv : Value (center z P) (center z Q) 18 180 13 v) :
    ∃ d : K, d ≠ 0 ∧ 4*v^4*(amplitude f 9 z*d) = -(2*J) ∧
      160*d^5*amplitude g 30 z = -243*(4*J)*amplitude f 9 z := by
  obtain ⟨_,U,V,H,L,path,hg,t,hc,s,h₀,ho,hl'⟩ := alternative h hz hi (by decide)
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized t
  obtain ⟨d,hδ,hf⟩ := one_orbit hm ho hl'
  obtain ⟨M,hM,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hM
  have hJ := inward_source t.first t.second (path.keep (h.centered z))
  norm_num at hJ
  rw [← map_mul] at hJ
  have hp' := head_power t.first t.bp hm hd
    (u := M.eval z) (by rw [path.border_eq.1]; exact centered_top h.first hM) hp
  have hq' := head_power t.second t.bp hm hd
    (u := M.eval z) (by rw [path.border_eq.2]; exact centered_top h.second hM) hq
  rw [amplitude_factor hM]
  refine ⟨d,hδ,?_,?_⟩
  · have hr := (hv.shifts (by decide) path).next (by decide) t.ap t.bp t.first t.second
      (j := 2) (M := 75) (by decide) (by decide)
    have hw : OneFortyFour.Fractional U V H := ⟨t,s,h₀⟩
    rw [hf] at hp' hq'
    exact fifth h.jn hp' hq' hJ (hg.child t hc s 0 h₀ (by decide)) (read_five hw hg hr)
  · obtain ⟨G,hG,_,hcoeff⟩ := e.split_at (j := 8) (l := 30) ht hl (by decide)
      hz path hg t hc s (p := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
      (by decide) (by decide)
    have hn' := mul_ne_zero (C_ne_zero.mpr hn) hm.ne_zero
    have hx := source_equation e hn' hp' hq' (mul_ne_zero (by norm_num : (4:K) ≠ 0) h.jn) hJ hG
    rw [← hcoeff]
    exact source_coefficient hδ hn (by rw [hf]) hx

end J2.CoupledNines
