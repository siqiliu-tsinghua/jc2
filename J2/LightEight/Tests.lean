module

public import J2.LightEight.Extra

/-! # A single product family for the ordinary and corrected moments -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}

def probe4 (a b c u w τ v : K) (j l k i : ℕ) :=
  pair a c u^j*bar b w^l*extra a b c u w τ v^k*bar 0 w^i

theorem Setup.moments (h : Setup P Q R f J a b c u w κ μ)
    (hr : r ≤ 3) (hm : l+k+i ≤ r) (hl : (16:ℤ)*j-8*l-k+8*i ≤ 8*r+23) :
    Vanishes P Q (probe4 a b c u w (slope a b κ) (shift a b c u w κ μ) j l k i) r := by
  have hf (z s : K) (hg : Cost (heavy z s) 1 (pair a c u) 2 0) :
      Cost (heavy z s) 1 (probe4 a b c u w (slope a b κ) (shift a b c u w κ μ) j l k i)
        (j*2+l*1+k*3+i*1) r := by
    exact ((((hg.pow j).mul ((Cost.free _ _ (j := 1) (bar_bound b w)).pow l)).mul
      ((heavy_extra _ _ _ _ _ _ _ hg).pow k)).mul
      ((Cost.free _ _ (j := 1) (bar_bound 0 w)).pow i)).mono (by omega)
  refine h.test hr (hf _ _ (heavy_pair _ _ _).1) (hf _ _ (heavy_pair _ _ _).2) ?_
  exact (((((Cost.free _ _ (j := 2) (pair_bound a c u)).pow j).mul
    ((light_bar b w κ μ).pow l)).mul ((light_extra a b c u w κ μ).pow k)).mul
      ((Cost.free _ _ (j := 1) (bar_bound 0 w)).pow i)).mono (by omega)

structure Tests (P Q : Plane K) (a b c u w τ v : K) : Prop where
  vanish : ∀ (r j l k i : ℕ), r ≤ 3 → l+k+i ≤ r → (16:ℤ)*j-8*l-k+8*i ≤ 8*r+23 →
    Vanishes P Q (probe4 a b c u w τ v j l k i) r

theorem tests (h : Three P Q R f J a b c u w) :
    ∃ τ v, Tests P Q a b c u w τ v := by
  obtain ⟨κ,μ,hg⟩ := chain (h.shift b) h.light
  have ht : Setup P Q R f J a b c u w κ μ := ⟨h,hg⟩
  exact ⟨_,_,⟨fun _ _ _ _ _ => ht.moments⟩⟩

end J2.LightEight
