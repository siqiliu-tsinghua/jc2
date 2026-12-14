module

public import J2.LightJet.Piece
public import J2.Residue.CarryQuadratic
public import J2.Local.Perturbed

/-! # Transporting a spectral parameter through the common shifts -/

@[expose] public section
noncomputable section
namespace J2.LightJet
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q U V R S H G : Plane K} {A B D F L M W : Polynomial K}
    {v z J d : K} {i m n N : ℕ}
    {r s c k a E : ℕ}

def spectral (n : ℕ) (d : K) (P : Plane K) := P+MvPolynomial.C d*x K^n

@[simp] theorem spectral_border (hn : 0 < n) (d : K) (P : Plane K) :
    border (spectral n d P) = border P := by simp [spectral,hn.ne']

@[simp] theorem spectral_center (z : K) (n : ℕ) (d : K) (P : Plane K) :
    center z (spectral n d P) = spectral n d (center z P) := by simp [spectral,center]

theorem spectral_bound (hp : Bound (inward a 1) P (-((a:ℤ)*m))) (he : a*m ≤ E) (d : K) :
    Bound (inward a 1) (spectral E d P) (-((a:ℤ)*m)) := by
  exact hp.add (((bound_x K _).pow E).C_mul d |>.mono
    (by rw [inward_zero,← Nat.cast_mul]; omega))

theorem spectral_focus (hp : Bound (inward a 1) P (-((a:ℤ)*m)))
    (he : a*m+n = E) (d : K) :
    Cluster.focus a 1 m (spectral E d P) = spectral n d (Cluster.focus a 1 m P) := by
  have hh := spectral_bound hp (show a*m ≤ E by omega) d
  rw [← Nat.cast_mul] at hp hh
  apply mul_left_cancel₀ (pow_ne_zero (a*m) (MvPolynomial.X_ne_zero (R := K) (0:Fin 2)))
  change x K^(a*m)*_ = x K^(a*m)*_
  unfold Cluster.focus
  rw [← Nat.cast_mul,← zoom_eq hh,spectral,spectral,mul_add,← zoom_eq hp]
  simp only [zoom,map_add,map_mul,map_pow,subst_C,subst_x,pow_one,← he,pow_add]
  ring

def translate (α β : K) (T : Plane K) :=
  y K+MvPolynomial.C α*x K+MvPolynomial.C β*x K^2+x K^3*T

/-- Choose a single translated coordinate before both the test weight
and the spectral parameter. -/
theorem carry (path : Shifts r s c k P Q U V) :
    ∃ α β T, ∀ {E m N i : ℕ} {d v : K} {G : Plane K}, 0 < m →
      Value (spectral E d P) (G*Q) m N i v →
      Value (spectral E d U) (subst (x K) (translate α β T) G*V) m N i v := by
  induction path with
  | refl =>
    exact ⟨0,0,0,fun _ h => by simpa [translate] using h⟩
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨α,β,T,h⟩ := ih
    let S := subst (x K) (shiftY a z) T
    obtain ⟨u,v,L,he⟩ : ∃ u v L, subst (x K) (shiftY a z) (translate α β T) = translate u v L := by
      have ha := t.ap
      by_cases h₁ : a = 1
      · exact ⟨z+α,β,S,by simp [S,translate,shiftY,h₁]; ring⟩
      by_cases h₂ : a = 2
      · exact ⟨α,z+β,S,by simp [S,translate,shiftY,h₂]; ring⟩
      refine ⟨α,β,S+MvPolynomial.C z*x K^(a-3),?_⟩
      simp only [translate,map_add,map_mul,map_pow,subst_C,subst_x,subst_y]
      change shiftY a z+_+_+x K^3*S = _
      rw [shiftY,show x K^a = x K^(a-3)*x K^3 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
      ring
    refine ⟨u,v,L,?_⟩
    intro E m N i d w G hm hv
    have hw := (h hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,he] at hw
    simpa only [spectral,map_add,map_mul,map_pow,subst_C,subst_x] using hw

end J2.LightJet
