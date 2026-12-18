module

public import J2.Fourteen23.Translation

/-! # Both first deformation rows vanish in the chosen frame -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem linear (h : localJac 4 6 P Q = x K^0*vertical (C J)) :
    3*coeffX P 1*derivative (border Q)-6*derivative (coeffX P 1)*border Q+
    4*border P*derivative (coeffX Q 1)-5*derivative (border P)*coeffX Q 1 = 0 := by
  have hx := congrArg (fun U => coeffX U 1) h
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num at hx
  linear_combination hx

omit [CharZero K] [IsAlgClosed K] in
theorem bracket (h : localJac 4 6 P Q = x K^0*vertical (C J)) :
    4*border P*derivative (border Q)-6*derivative (border P)*border Q = C J := by
  have ht := congrArg border h
  rw [border_localJac,pow_zero,one_mul,border_vertical] at ht
  norm_num at ht
  linear_combination ht

theorem LocalQuiet.stationary (h : LocalQuiet P Q f J) :
    coeffX (angP P) 1 = 0 ∧ coeffX (angQ Q) 1 = 0 := by
  obtain ⟨a,L,t,_⟩ := h.terminal
  obtain ⟨b,hb,he⟩ := h.source
  have ht := h.tied
  obtain ⟨h₀,h₁⟩ := h.bounds
  have hw := short t.da t.db (row_le ht.first (i := 1) (by decide)) h₀ h₁
  obtain ⟨c,hc⟩ := first_constant hw (gap ht.first (by decide)) (gap ht.second (by decide))
    (t.first 0 (by decide) (by decide)) (t.second 1 (by decide) (by decide))
  obtain ⟨v,hp,hq⟩ := constant_change (bracket he) hb (linear he) hc
  obtain ⟨u,hu⟩ := amp (A := border (angP P)) (by rw [t.da];decide) (border (angQ Q))
  have hn := h.amplitudes 0 (.inl rfl) u (by simpa)
  have hm := h.one.amplitude (by decide) (by decide) t.da (.inl rfl) (by intro; contradiction)
  rw [coeffX_vertical_mul,map_mul,border_vertical] at hm
  exact first_zero (by rw [t.da];decide) hu hn hp hq hm

theorem Quiet.stationary (h : Quiet P Q R f J) :
    coeffX (angP P) 1 = 0 ∧ coeffX (angQ Q) 1 = 0 :=
  h.localQuiet.stationary

end J2.Fourteen23
