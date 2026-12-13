module

public import J2.Approx.Terminal
public import J2.Poles.DoubleForm

/-! # The linear coefficient at an unsplit double center -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {u L z : K} {A B g : Polynomial K}
    {a b i j k r s c : ℕ}

theorem Bound.initial_entry (hp : Bound (inward a b) P (-((a:ℤ)*k))) (hb : 0 < b)
    (he : b*i+a*j = a*k) : (initialCol P a b k).coeff j = entry P i j := by
  have hw : wt (inward a b) (idx i j) = -((a:ℤ)*k) := by
    rw [wt_inward,idx_left,idx_right,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,he,Nat.cast_mul]
  have hh := profile_coeff (homogeneous_face (inward a b) (-((a:ℤ)*k)) P)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) hw
  rw [idx_right,coeff_face,ite_eq_left hw] at hh
  rw [initialCol,hp.border_reindex,hh]
  rfl

variable [CharZero K]

theorem EndForm.cube (e : EndForm 2 3 2 3 A B u L) (hu : u ≠ 0) :
    A.coeff 1 ^ 3 = (-8*L/9)*u := by
  obtain ⟨ha,hb⟩ := Poles.DoubleForm.shape e (by decide) rfl
  obtain ⟨h₀,h₁,h₂⟩ := Poles.DoubleForm.equations (r := 2) (s := 3) (by decide) rfl ha hb e.eqn
  norm_num at h₀ h₁ h₂
  apply mul_left_cancel₀ (pow_ne_zero 3 hu)
  linear_combination (A.coeff 1)^2/3*h₂ + (2/3*A.coeff 1*u^2)*h₁ - (8/9*u^4)*h₀

variable [IsAlgClosed K]

theorem PowerRow.double_linear (h : PowerRow 2 P a g)
    (path : Shifts r s c 2 (center z P) Q U V) (hp : Starts U 4)
    (hb : Bound (inward a 3) U (-((a:ℤ)*4))) (hc : a.Coprime 3) :
    (initialCol U a 3 4).coeff 1 = (derivative g).eval z := by
  obtain ⟨S,T,he,ht⟩ := ((h.at_center z).shifts path).repr
  have hs := starts_pow (n := 2) (m := 2) hp he h.pos (by decide)
  have hw := hs.power_bound (r := 2) hp (by decide) (by decide) (b := 3) hb
    ⟨T,he⟩ (by omega) h.pos
  have h₂ : Bound (inward a 3) (S^2) (-((a:ℤ)*4)) :=
    (hw.pow 2).mono (by norm_num; omega)
  have hj : (initialCol (S^2) a 3 4).coeff 1 = 0 := by
    have hz := hw.initial_gap hc (i := 0) (by decide) (by decide)
    have hh : initialCol (S^2) a 3 4 = (initialCol S a 3 2)^2 := by
      unfold initialCol
      rw [show -((a:ℤ)*↑(4:ℕ)) = ↑(2:ℕ)*-((a:ℤ)*↑(2:ℕ)) by push_cast; ring,
        hw.reindex_pow,map_pow]
    rw [hh,sq,coeff_mul]
    simp [Finset.Nat.antidiagonal_succ,hz]
  have hread : 3*a+a*1 = a*4 := by omega
  rw [h₂.initial_entry (b := 3) (by decide) hread] at hj
  have hh := congrArg (fun W => entry W a 1) he
  rw [entry_sub,hj,sub_zero] at hh
  have hh' := entry_pad T 0 1 a
  rw [zero_add] at hh'
  rw [Bound.initial_entry (b := 3) hb (by decide) hread,hh,hh',entry,← border_coeff,ht]
  have hh'' := congrArg (eval 0) (derivative_comp g (X+C z))
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hh''
  simpa using hh''

end J2
