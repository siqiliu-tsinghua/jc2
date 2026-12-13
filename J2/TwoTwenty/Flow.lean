module

public import J2.TwoTwenty.First

/-! # Transport of a source row by the first correction -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K]
  {r s : ℕ} {δ J : K} {f g F G H I U V : Polynomial K}

local notation "D" => GD.radial

def flow (r i : ℕ) (U V f : Polynomial K) :=
  (((r:Polynomial K)-i)*V+5*(i:Polynomial K)*U)*f-U*D f

theorem flow_zero (r : ℕ) (U V f : Polynomial K) : flow r 0 U V f = action r U V f := by
  simp [flow,action]

def transport (r s i j : ℕ) (U V w : Polynomial K) :=
  (((r:Polynomial K)+s-i-j-1)*V+5*(1+(i:Polynomial K)+j)*U-D U)*w-U*D w

set_option maxHeartbeats 1800000 in
theorem flow_pair (r s i j : ℕ) (U V f g : Polynomial K) :
    pair r s (i+1) j (flow r i U V f) g + pair r s i (j+1) f (flow s j U V g) =
      transport r s i j U V (pair r s i j f g) := by
  simp only [flow,pair,transport,GD.radial,derivative_mul,derivative_natCast,derivative_X,
    map_add,map_sub,Nat.cast_add,Nat.cast_one,derivative_ofNat]
  ring

def nextSource (U V w : Polynomial K) := (5*V+10*U-D U)*w-U*D w

theorem transport_one (hrs : r+s = 7) {i j : ℕ} (hij : i+j = 1) (w : Polynomial K) :
    transport r s i j U V w = nextSource U V w := by
  rw [transport,nextSource,← Nat.cast_add,hrs,sub_sub _ (i:Polynomial K) (j:Polynomial K),
    add_assoc 1,← Nat.cast_add,hij]
  push_cast
  ring

theorem transported (hrs : r+s = 7) (h : First r s δ f g F G U V) :
    linear r s 2 f g (flow r 1 U V F) (flow s 1 U V G) + 2*pair r s 1 1 F G =
      nextSource U V (linear r s 1 f g F G) := by
  have h₁ := flow_pair r s 1 0 U V F g
  have h₂ := flow_pair r s 0 1 U V f G
  rw [transport_one hrs (by decide),flow_zero,← h.two] at h₁
  rw [transport_one hrs (by decide),flow_zero,← h.one] at h₂
  simp only [linear,nextSource,show D (pair r s 1 0 F g+pair r s 0 1 f G) =
    D (pair r s 1 0 F g)+D (pair r s 0 1 f G) by rw [GD.radial,map_add,mul_add]; rfl]
  unfold nextSource at h₁ h₂
  linear_combination h₁+h₂

theorem source_change (h : First r s δ f g F G U V) (J : K) :
    nextSource U V (3*(C δ*X)*(C J*X^31)) =
      3*(C δ*X)*(-V+4*U+3*(C δ*X))*(C J*X^31) := by
  have he : D (3*(C δ*X)*(C J*X^31)) = 32*(3*(C δ*X)*(C J*X^31)) := by
    rw [D_mul,D_const,D_X_pow]
    norm_num [GD.radial,derivative_mul,map_ofNat]
    ring
  rw [nextSource,he]
  linear_combination 3*(C δ*X)*(C J*X^31)*h.source

theorem vertical (r s : ℕ) (A f g : Polynomial K) :
    linear r s 2 f g ((r:Polynomial K)*A*f) ((s:Polynomial K)*A*g) =
      ((r:Polynomial K)+s-2)*A*GD.theta s r f g := by
  simp only [linear_formula,wedge,GD.theta,GD.radial,derivative_mul,derivative_natCast,map_sub,
    Nat.cast_ofNat]
  ring

end J2.TwoTwenty
