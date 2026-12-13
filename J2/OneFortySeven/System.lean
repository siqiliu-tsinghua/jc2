module

public import J2.OneFortySeven.Border

/-!
# The coefficient systems of the two septic branches

The initial coefficient is either zero, or can be scaled to one.
The zero case still retains the nonzero source.
-/

@[expose] public section
namespace J2.OneFortySeven
open Check

def system (r : ℕ) (v : ℤ) : System := fun i j =>
  if i < 31 then sourceRow r i j
  else if i = 31 then periodRow r j
  else if i = 32 then borderRow r r j
  else if i = 33 then borderRow r 7 j
  else if i = 34 then shapeRow r
  else if i = 35 then trimRow r j
  else if i = 36 then initialRow r v
  else if i ≤ 60 then rimRow r r (i-36) j
  else rimRow r 7 (i-60) j

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {r : ℕ} {P Q H : Plane K} {g J d z : K} {v : ℤ}

theorem BoundedFrame.solution (h : BoundedFrame r P Q (mother r g) J d)
    (hs : Shape r g) (hv : initial r P = v) :
    ∃ σ : ℕ → K, Solution σ (system r v) ∧ value σ (label 2) ≠ 0 := by
  obtain ⟨V,h',hz⟩ := h.trim_to 21
  obtain ⟨U,he,hu⟩ := h'.primitive
  refine ⟨assignment P V U J d g,fun i j => ?_,aux_j.trans_ne h.jn⟩
  have hp := h'.first_grid U g
  have hq := h'.second_grid U g
  unfold system
  split
  · exact h'.source U g i j
  split
  · exact period_row h.pos hp h.first he hu j
  split
  · exact border_row hp h.first aux_g j
  split
  · exact border_row hq h'.second aux_g j
  split
  · exact shape_row hs aux_g
  split
  · exact cleared_row h.pos hq hz j
  split
  · exact initial_row hp hv
  split
  · exact moment_row hp h.left aux_d _ _
  · exact moment_row hq h'.right aux_d _ _

def Impossible (K : Type*) [Field K] (r : ℕ) (v : ℤ) : Prop :=
  ∀ {σ : ℕ → K}, Solution σ (system r v) → value σ (label 2) ≠ 0 → False

theorem exclude_pair (hr : r = 2 ∨ r = 3)
    (hz : Impossible K r 0) (ho : Impossible K r 1)
    (h : Routed P Q H z r 7 15 6 15 6 3 1 3 2 (r+2) ⟨15,3,[]⟩) : False := by
  obtain ⟨_,_,g,_,hg,hf⟩ := frame hr h
  obtain ⟨A,B,c,hb,hp,hq⟩ := hf.rims
  by_cases hi : initial r A = 0
  · obtain ⟨_,hs,hn⟩ := (BoundedFrame.mk hb hp hq).solution hg (v := 0) (by simpa)
    exact hz hs hn
  have ha : 0 < 7-r := by omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (initial r A)⁻¹ ha
  have hn : t ≠ 0 := fun e => inv_ne_zero hi (by rw [← ht,e,zero_pow ha.ne'])
  obtain ⟨J',hb'⟩ := hb.scale hn
  have hv : initial r (dilate t 1 1 A) = ((1:ℤ):K) := by
    unfold initial
    rw [entry_dilate,ht,one_pow,mul_one,one_mul,Int.cast_one]
    exact inv_mul_cancel₀ hi
  obtain ⟨_,hs,hn'⟩ := (BoundedFrame.mk hb' (hp.scale hn) (hq.scale hn)).solution hg hv
  exact ho hs hn'

end J2.OneFortySeven
