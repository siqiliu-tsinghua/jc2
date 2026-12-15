module

public import J2.DoubleSeven.Probe
public import J2.Moment.FactorWeight

/-! # Two successive order estimates at a diagonal group -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {r t : ℕ} {G D : Plane K}

/-- The successive multiplicities and widths above one diagonal group.
The integer t counts extra rows allowed by the last strict estimate. -/
structure DiagonalGroup (P : Plane K) (k l t : ℕ) (p : K[X]) : Prop extends Axial P k l where
  small : k ≤ 32
  ne : p ≠ 0
  local_bound : ∀ (b : K) (n : ℕ), 0 < n → (border (along P l)).rootMultiplicity b = n →
    ∃ m : ℕ, 0 < m ∧ m ≤ p.rootMultiplicity b ∧ n ≤ m*(32-k) ∧ t*n < 32-k ∧
      Bound (inward 1 m) (center b (along P l)) (-(n:ℤ))

theorem Outer.line (h : Outer P Q R f J) (ho : (rim P).rootMultiplicity 0 = k)
    (hk : (k = 8 ∧ t = 2) ∨ (k = 16 ∧ t = 0)) (hl : l+k = 40) :
    ∃ c : K, DiagonalGroup P k l t (X-C c) := by
  classical
  have ha := (h.to_axis ho (by omega) hl).resolve_right (by rintro ⟨_,_⟩; omega)
  have g := h.axis_of ho hl ha
  obtain ⟨c,hc⟩ := h.axis_single g (by omega)
  refine ⟨c,g,by omega,X_sub_C_ne_zero _,?_⟩
  intro b n hn hb
  have hbc : b = c := by
    by_contra hh
    have hh' := Cover.two_orders (show border (along P l) ≠ 0 from
      by rw [g.column]; exact g.top.faceCol_ne (by decide)) hh
    rw [g.degree,hb,hc] at hh'
    omega
  subst b
  have hnk : n = k := hb.symm.trans hc
  refine ⟨1,by decide,by rw [rootMultiplicity_X_sub_C]; simp,by omega,?_,h.width g hb (by decide) (by omega)⟩
  rcases hk with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega

theorem Outer.large_group (h : Outer P Q R f J) (ho : (rim P).rootMultiplicity 0 = 24)
    (hl : Bound (axis 0) P 16) : ∃ p : K[X], p.Monic ∧ p.natDegree = 3 ∧ DiagonalGroup P 24 16 0 p := by
  have g := h.axis_of ho rfl hl
  obtain ⟨p,hp,hd,he⟩ := h.cubic g
  refine ⟨p,hp,hd,g,by decide,hp.ne_zero,?_⟩
  intro b n hn hb
  have hh := hb.symm.trans (he b)
  exact ⟨_,by omega,le_rfl,by omega,by omega,h.width g hb (by omega) (by omega)⟩

private theorem drop {i u s t d r n m k j : ℕ} (hk : 0 < k) (hs : k ≤ 32)
    (hm : 0 < m) (hd : d*n < 32-k)
    (hi : i+r = 17+j) (hu : 1*i+1*(k-1) = u+s) (hj : (j:ℤ) ≤ r+d+s+t)
    (hw : (m:ℤ)*↑(32-k:ℕ) ≤ (m*(↑(32-k:ℕ)+(u:ℤ)-48)-↑(m*t:ℕ))*n) : False := by
  have h₁ : (↑(32-k:ℕ):ℤ)+u-48-t ≤ d := by omega
  rw [Nat.cast_mul,← mul_sub,mul_assoc] at hw
  have h₂ := le_of_mul_le_mul_left hw (Int.natCast_pos.mpr hm)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg n)
  have h₄ : (d:ℤ)*n < ↑(32-k:ℕ) := by exact_mod_cast hd
  omega

theorem DiagonalGroup.kill (h : DiagonalGroup P k l d p) (hp : Bound (dir 1 1) P 40) (hk : 0 < k)
    (ha : Test z p G j ((r:ℤ)+d)) (hi : i+r = 17+j) (hu : i+2*32 < B)
    (hv : Piece (rev P) (center z (reindex (dir 1 1) j 1 G)*V) U D k B)
    (he : border U = X^k) (hn : entry D i (k-1) ≠ 0)
    (hs : Source (rev P) V 32 48 (-2)) : False := by
  obtain ⟨s,t,hj,W,hw⟩ := ha.factor
  rw [mul_assoc] at hw
  have hb : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (rev P) (-((↑(1:ℕ):ℤ)*k)) := by
    simpa using h.bound
  have hk' : 1*k ≤ 1*32 := by simpa using h.small
  obtain ⟨u,N,T,hu',_,ht,hT,hn'⟩ := hv.gain hk he hu hn (by decide) (by decide) hk' hb hw
  have hs' := hs.change (by decide) hk' hb
  norm_num at ht hT hs'
  rw [to_along hp h.sum] at hT hs'
  obtain ⟨b,n,A,R,hh,_,hc,hR,ha',hr⟩ := hT.pole hk (by omega : u < N) hn'
  obtain ⟨m,hm,hp',hl,hd,hb'⟩ := h.local_bound _ _ hh hc
  rw [map_mul] at hR
  have hh' : Bound (inward (↑(1:ℕ)) m) (center b (along P l)) (-((↑(1:ℕ):ℤ)*n)) := by
    simpa using hb'
  have hw' := hR.factor_weight hh ha' ht hr (hs'.centered b) (by omega) (by decide)
    hm (by simpa) hh' (L := m*t) (by
      rw [map_mul,map_mul]
      exact dvd_mul_of_dvd_left (zoom_order h.ne hp' t) _)
  exact drop hk h.small hm hd hi hu' hj hw'

end J2.DoubleSeven
