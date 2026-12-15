module

public import J2.LightEight.Weight

/-! # Additive costs of polynomial probes on the three exterior groups -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}
    {e e' : ℤ}

abbrev Path (K : Type*) [Field K] := Plane K →ₐ[K] Plane K

def focus (z : K) : Path K := (zoom 1 1).comp (center z)
def heavy (z w : K) := (focus w).comp (focus z)
def light (b w κ μ : K) : Path K :=
  (zoom 1 8).comp ((center μ).comp ((focus κ).comp (heavy b w)))

def view (p : Path K) (j : ℕ) (G : Plane K) :=
  p (reindex (dir 1 1) j 1 G)

variable {p₀ : Path K}

structure Cost (p : Path K) (d : ℕ) (G : Plane K) (j : ℕ) (e : ℤ) : Prop where
  bound : Bound (dir 1 1) G j
  factor : ∃ i : ℕ, (d:ℤ)*j ≤ e+i ∧ x K^i ∣ view p j G

theorem Cost.free (p : Path K) (d : ℕ) (h : Bound (dir 1 1) G j) :
    Cost p d G j ((d:ℤ)*j) := ⟨h,0,by simp,by simp⟩

theorem Cost.mono (h : Cost p₀ d G j e) (he : e ≤ e') : Cost p₀ d G j e' := by
  obtain ⟨i,hv,hi⟩ := h.factor
  exact ⟨h.bound,i,by omega,hi⟩

theorem Cost.mul (h : Cost p₀ d G j e) (g : Cost p₀ d T k e') :
    Cost p₀ d (G*T) (j+k) (e+e') := by
  obtain ⟨i,hv,hi⟩ := h.factor
  obtain ⟨n,hw,hn⟩ := g.factor
  refine ⟨by rw [Nat.cast_add]; exact h.bound.mul g.bound,i+n,?_,?_⟩
  · rw [Nat.cast_add,mul_add]; omega
  rw [view,Nat.cast_add,h.bound.reindex_mul g.bound,map_mul,pow_add]
  exact mul_dvd_mul hi hn

theorem Cost.sub (h : Cost p₀ d G j e) (g : Cost p₀ d T j e) :
    Cost p₀ d (G-T) j e := by
  obtain ⟨i,hv,hi⟩ := h.factor
  obtain ⟨n,hw,hn⟩ := g.factor
  refine ⟨h.bound.sub g.bound,min i n,by omega,?_⟩
  rw [view,map_sub,map_sub]
  exact dvd_sub ((pow_dvd_pow _ (min_le_left i n)).trans hi)
    ((pow_dvd_pow _ (min_le_right i n)).trans hn)

theorem Cost.pow (h : Cost p₀ d G j e) (n : ℕ) :
    Cost p₀ d (G^n) (n*j) (n*e) := by
  induction n with
  | zero =>
    simp only [zero_mul,Nat.cast_zero,pow_zero]
    simpa using Cost.free p₀ d (j := 0) (G := 1) (by simpa using (bound_y K (dir 1 1)).pow 0)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem heavy_position (z w : K) :
    heavy z w (y K) = MvPolynomial.C z+x K*(MvPolynomial.C w+x K*y K) := by
  simp only [heavy,focus,AlgHom.comp_apply,zoom,center,map_mul,map_add,
    subst_x,subst_y,subst_C,pow_one]
  ring

def tail (κ μ : K) := MvPolynomial.C κ+x K^8*(MvPolynomial.C μ+x K*y K)

theorem light_position (b w κ μ : K) :
    light b w κ μ (y K) = MvPolynomial.C b+x K^8*(MvPolynomial.C w+x K^8*tail κ μ) := by
  simp only [light,AlgHom.comp_apply,heavy_position,focus,zoom,center,map_mul,map_add,
    subst_x,subst_y,subst_C,pow_one,tail]
  ring

theorem heavy_x (a c : K) : heavy a c (x K) = x K := by
  simp [heavy,focus,center,zoom]

theorem light_x (b w κ μ : K) : light b w κ μ (x K) = x K^8 := by
  simp [light,heavy,focus,center,zoom]

theorem fix (p : Path K) (c : K) : p (MvPolynomial.C c) = MvPolynomial.C c :=
  p.commutes c

end J2.LightEight
