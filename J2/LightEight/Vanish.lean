module

public import J2.LightEight.Cost
public import J2.DoubleSeven.Three

/-! # A weighted vanishing criterion with two extra inverse-power corrections -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {G V' D N' : Plane K} {κ μ τ : K} {r t N : ℕ}

theorem exclude_heavy (h : DiagonalGroup P 16 24 0 (X-C c)) (hp : Bound (dir 1 1) P 40)
    (ha : Cost (heavy z c) 1 G j r) (hi : i+r = 17+j)
    (hv : Piece (rev P) (center z (reindex (dir 1 1) j 1 G)*V) U D 16 (i+65))
    (he : border U = X^16) (hn : entry D i 15 ≠ 0) (hs : Source (rev P) V 32 48 (-2)) : False := by
  classical
  have hb : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (rev P) (-((↑(1:ℕ):ℤ)*16)) := by
    simpa using h.bound
  obtain ⟨u,N,T,hu,_,ht,hT,hn'⟩ := hv.gain (by decide) he (by omega : i+2*32 < i+65) hn
    (by decide) (by decide) (by decide) hb (L := 0) (U := liftAt z j G) (by simp [liftAt])
  have hs' := hs.change (by decide) (by decide : 1*16 ≤ 1*32) hb
  norm_num at ht hT hs' hu
  have hto := to_along hp h.sum
  norm_num at hto
  rw [hto] at hT hs'
  obtain ⟨b,n,A,R,hh,_,hc,hR,ha',hr⟩ := hT.pole (by decide) (by omega : u < N) hn'
  obtain ⟨m,hm,hp',_,_,hb'⟩ := h.local_bound _ _ hh hc
  have hbc := (rootMultiplicity_pos (X_sub_C_ne_zero _)).mp (hm.trans_le hp')
  simp only [IsRoot.def,eval_sub,eval_X,eval_C,sub_eq_zero] at hbc
  subst b
  rw [rootMultiplicity_X_sub_C,ite_eq_left rfl] at hp'
  rw [show m = 1 by omega] at hb'
  have hh' : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (center c (DoubleSeven.along P 24))
      (-((↑(1:ℕ):ℤ)*n)) := by simpa using hb'
  obtain ⟨k,hk,hg⟩ := ha.factor
  rw [map_mul] at hR
  have hv' := hR.factor_weight hh ha' ht hr (hs'.centered c) (by omega) (by decide)
    (by decide) (by omega) hh' (L := k) hg
  norm_num at hv' hk
  have ht' : (16:ℤ)+u-48-k ≤ 0 := by omega
  have := mul_nonpos_of_nonpos_of_nonneg ht' (Int.natCast_nonneg n)
  omega

structure Setup (P Q R : Plane K) (f : K[X]) (J a b c u w κ μ : K) : Prop extends
    Three P Q R f J a b c u w where
  line : Chain (J2.tilt b P) w κ μ

theorem Setup.test (h : Setup P Q R f J a b c u w κ μ) (hr : r ≤ 3)
    (h₁ : Cost (heavy a c) 1 G j r) (h₂ : Cost (heavy 0 u) 1 G j r)
    (h₃ : Cost (light b w κ μ) 8 G j (8*r+23)) : Vanishes P Q G r := by
  have hg := h₁.bound
  have hp : Bound (dir 1 (↑(1:ℕ))) P (↑(40:ℕ)*(↑(1:ℕ):ℤ)) := by simpa using h.boundP
  have hq : Bound (dir 1 (↑(1:ℕ))) Q (↑(60:ℕ)*(↑(1:ℕ):ℤ)) := by simpa using h.boundQ
  obtain ⟨_,s⟩ := table h.table.monic (by decide) (by decide) hp hq
  obtain ⟨T,u⟩ := table h.table.monic (by decide) (by decide) hp (n := j+60)
    (Q := G*Q) (by simpa using hg.mul h.boundQ)
  refine ⟨j,T,u,?_⟩
  by_contra hn
  let i := 17+j-r
  have hi : i+r = 17+j := by unfold i; omega
  have hs : Source (rev P) (invert 1 60 Q) 32 48 (-2) := by
    simpa [rev,invert] using s.source (E' := 32) (F' := 48) h.source (by decide) rfl rfl
  have hn' : entry (invert 1 (j+60) T) i 39 ≠ 0 := by
    rw [u.reverse_entry (i := 4+r) (by omega)]
    exact hn
  have hu := u.reverse (i+65)
  have hx : invert 1 (j+60) (G*Q) = reindex (dir 1 1) j 1 G * invert 1 60 Q := by
    simp only [invert,Nat.cast_one,mul_one,Nat.cast_add]
    exact hg.reindex_mul h.boundQ _
  rw [hx,show invert 1 40 P = rev P by simp [invert,rev]] at hu
  obtain ⟨z,k,A,D,hk,_,hz,hv,he,hw⟩ := hu.pole (by decide) (by omega : i < i+65) hn'
  rw [h.border_rev] at hz
  have hh := hs.centered z
  rw [rev_shift h.boundP] at hh
  rw [rev_shift h.boundP,map_mul] at hv
  rcases h.cover z (by omega) with rfl|rfl|rfl
  · rw [h.orders₀] at hz
    subst k
    rw [J2.tilt_zero] at hv hh
    exact exclude_heavy h.two h.boundP h₂ hi hv he hw hh
  · rw [h.orders₁] at hz
    subst k
    exact exclude_heavy h.one (h.shift z).boundP h₁ hi hv he hw hh
  · rw [h.orders₂] at hz
    subst k
    obtain ⟨l,hl,hv'⟩ := h₃.factor
    have hv'' := h.line.weight h.light (h.shift z).boundP
      ⟨hh,A,D,_,by omega,hv,he,hw⟩ hv'
    omega

end J2.LightEight
