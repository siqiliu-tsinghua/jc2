module

public import J2.LightEight.Second
public import J2.Moment.FactorWeight

/-! # A strict weight inequality after following all three common coefficients -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}
    {E : ℕ} {δ : ℤ}

def Active (P G V : Plane K) (E : ℕ) (δ : ℤ) (i : ℕ) :=
  Source P V E 48 δ ∧ ∃ (D T : Plane K) (N : ℕ),
    i+2*E < N ∧ Piece P (G*V) D T 8 N ∧ border D = X^8 ∧ entry T i 7 ≠ 0

def advance (P : Plane K) := reindex (inward 1 1) (-8) 1 P
def expand (P : Plane K) := zoom 1 1 P

omit [CharZero K] in
theorem Active.advance_at (g : Active P G V E δ i)
    (he : 8 ≤ E) (hc : δ ≤ 0) (hp : Bound (inward 1 1) P (-8))
    (ho : (border (advance P)).rootMultiplicity z = 8)
    (hd : (border (advance P)).natDegree = 8) :
    Active (center z (advance P)) (center z (expand G)) (center z (expand V))
      (E-8) (δ-1) (i+7) := by
  obtain ⟨hs,D,T,N,hi,h,hb,ht⟩ := g
  have hw : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-((↑(1:ℕ):ℤ)*8)) := by simpa using hp
  have hE : 1*8 ≤ 1*E := by omega
  obtain ⟨j,n,U,hj,_,hn,hu,hU⟩ := h.gain (by decide) hb hi ht (by decide) (by decide) hE hw
    (L := 0) (U := zoom 1 1 G) (by rw [pow_zero,one_mul])
  have hj' : j = i+7 := by omega
  subst j
  have hs' := hs.change (by omega) hE hw
  norm_num at hs' hu
  obtain ⟨w,k,A,R,hk,_,ho',hr,ha,hR⟩ := hu.pole (by decide) (by omega : i+7 < n) hU
  change (border (advance P)).rootMultiplicity w = k at ho'
  have hwz : w = z := by
    by_contra hh
    have hh' := Cover.two_orders (show border (advance P) ≠ 0 by
      intro hv; rw [hv,natDegree_zero] at hd; omega) hh
    rw [ho,ho',hd] at hh'
    omega
  subst w
  have hk' : k = 8 := ho'.symm.trans ho
  rw [hk'] at hr ha hR
  rw [map_mul] at hr
  exact ⟨hs'.centered z,A,R,n,by omega,hr,ha,hR⟩

def deep (w κ μ : K) (G : Plane K) :=
  zoom 1 8 (center μ (expand (center κ (expand (center w G)))))

theorem Chain.weight (g : Chain P w κ μ) (h : DiagonalGroup P 8 32 2 (X-C w))
    (hp : Bound (dir 1 1) P 40) (v : Active (rev P) G V 32 (-2) i)
    (hd : x K^l ∣ deep w κ μ (expand G)) : 8*(i:ℤ) ≥ 160+l := by
  have he : advance (rev P) = sheet P := to_along hp h.sum
  have h₀ := v.advance_at (by decide) (by decide) (by simpa using h.bound)
    (z := w) (by rw [he]; exact g.axial.order) (by rw [he]; exact h.degree)
  rw [he] at h₀
  have h₁ := h₀.advance_at (by decide) (by decide) g.axial.bound g.next.order g.axial.degree
  have h₂ := h₁.advance_at (by decide) (by decide) g.next.bound g.last g.next.degree
  obtain ⟨hs,D,T,N,hi,h',hb,ht⟩ := h₂
  have hv := h'.factor_weight (by decide) hb hi ht hs (by decide) (by decide : 0 < 1)
    (by decide : 0 < 8) (by decide) (by simpa [turn,advance] using full_bound g.last) hd
  norm_num at hv
  omega

end J2.LightEight
