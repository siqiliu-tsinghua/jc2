module

public import J2.TwentyFold.Weights
public import J2.TwentyFold.Gap
public import J2.Poles.EndForm

/-! # Terminal measurements at the marked twentyfold root -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

variable {T : ℕ → Plane K} {b v : K}
variable {A B S : K[X]} {c L : K} {k : ℕ}

structure Angle (U V : Plane K) : Prop where
  boundP : Bound (inward 4 3) U (-160)
  boundQ : Bound (inward 4 3) V (-240)
  term : ∃ f g c L, Terminal 2 3 20 3 33 (initialCol U 4 3 40)
    (initialCol V 4 3 60) f g c L

theorem Side.angle (h : Side P Q f z J) :
    ∃ u : K, Angle (localize z u P) (localize z u Q) := by
  have t := h.toFace.chart h.order (by decide)
  obtain ⟨_,_,path,t',tie⟩ := t.forced (by decide +kernel) (by decide : Nat.Coprime 4 3) (by decide)
  obtain ⟨u,rfl,rfl⟩ := Sixfold.linear path tie (by decide)
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [h.order] at hG
  have he := tie.endForm t' path h.first h.second (h.centered z) hG
    (d := 1) (by decide) (by decide) (by decide)
  obtain ⟨F,H,ht⟩ := he.compress
    (div_ne_zero (mul_ne_zero (by norm_num) h.jn) (by norm_num))
    (by decide) (by decide) (by decide) (q := 33) (by decide)
  exact ⟨u,tie.first,tie.second,F,H,_,_,ht⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Angle.zoom_eqn (h : Angle U V) (m n : ℕ) (z u : K) :
    zoom 4 3 (y K^m*(branchY z u^n*V)) =
      x K^(4*m+240)*(y K^m*(zoom 4 3 (branchY z u)^n*Cluster.focus 4 3 60 V)) := by
  have hq : zoom 4 3 V = x K^240*Cluster.focus 4 3 60 V :=
    zoom_eq (a := 4) (b := 3) (m := 240) h.boundQ
  rw [map_mul,map_mul,map_pow,map_pow,hq,show zoom 4 3 (y K) = x K^4*y K from subst_y ..,
    mul_pow,← pow_mul,pow_add]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem Angle.below (h : Angle U V) (hv : Value U (y K^m*(branchY z u^n*V)) 40 200 i v)
    (hm : m ≤ 3) (hi : 3*i < 84+4*m) : v = 0 := by
  by_contra hn
  have := hv.zoom_min hn (by decide) (by decide : 0 < 4) (by decide : 0 < 3)
    h.boundP ⟨_,h.zoom_eqn _ _ _ _⟩ (by omega)
  omega

omit [IsAlgClosed K] in
theorem Angle.missing (h : Angle U V)
    (t : Terminal 2 3 20 3 33 (initialCol U 4 3 40) (initialCol V 4 3 60) f g c L)
    (hv : Value U (y K^m*(branchY z u^n*V)) 40 200 i 0)
    (hz : z ≠ 0) (hi : 3*i = 84+4*m) (he : 3*k = 21+m) (hk : k ≤ 8)
    (hs : Jet 1 2 9 f S) : S.coeff k = 0 := by
  have ha := hv.zoom_to (by decide) (by decide : 0 < 4) (by decide : 0 < 3) h.boundP
    (h.zoom_eqn _ _ _ _) (j := 0) (M := 1) (by omega) (by omega)
  obtain ⟨R,hr,hr',hd⟩ := ha.read_zero (by decide) (by decide) t.da
  have hb : border (zoom 4 3 (branchY z u)) = C z := by simp [branchY,zoom]
  rw [map_mul,map_pow,border_y,map_mul,map_pow,hb,← map_pow,mul_left_comm] at hd
  have hn := pow_ne_zero n hz
  have hh : initialCol U 4 3 40 ∣ X^m*initialCol V 4 3 60-C (z^n)⁻¹*R := by
    have e := dvd_mul_of_dvd_right hd (C (z^n)⁻¹)
    rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at e
    exact e
  refine t.missing (p := 1) (j := 1) (w := m) (R := C (z^n)⁻¹*R)
    (by decide) (by omega) (by omega) rfl (by omega) ?_ ?_
    (by simpa only [pow_one] using hh) (hs.lower (by omega))
  · rw [degree_C_mul (inv_ne_zero hn)]
    exact hr
  rw [coeff_C_mul,show 1*(2*20)-1 = 40-1 by decide,hr',zero_mul,mul_zero]

end J2.TwentyFold
