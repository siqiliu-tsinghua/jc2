module

public import J2.Orbit363.Contact
public import J2.Orbit363.Approximation

/-! # The exterior estimates for all moving cubic tests -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}
variable [CharZero K] [IsAlgClosed K]

namespace Sheet
variable (h : Sheet P Q R f J)
include h

theorem enter (hz : (border (back P)).rootMultiplicity z = 22*d)
    (hd : d = 1 ∨ d = 2) (hk : k*d = 4)
    (he : x K^8 ∣ back P-S^22) (hg : zoom k 1 (center z G) = x K^p*H)
    (hi : i+2*176 < N) (hsmall : i+88+2*d < 182+8*j+k+p)
    (hp : Piece (center z (back P)) (center z ((G*S^j)*other Q)) U V (22*d) N)
    (hu : border U = X^(22*d)) (hv : entry V i (22*d-1) ≠ 0) : False := by
  have hs := h.start hz
  have hm : 0 < 22*d := by omega
  have hk' := four hk
  have hk₀ := Nat.pos_of_mul_pos_right (show 0 < k*d by omega)
  have hw := h.first_width hz hm hk'
  have hdv : x K^8 ∣ center z (back P) - center z S^22 := by
    simpa only [map_pow,map_sub,center,subst_x] using map_dvd (center z) he
  obtain ⟨hb,he'⟩ := contact hs hk (by rw [← Nat.cast_mul,hk'] at hw; exact hw) hdv (by decide)
  have ha := h.children hz hd hk
  have hfit := ha.fit (by omega) hk hw hb hdv rfl
  rw [map_mul] at hp
  have hh : zoom k 1 (center z (G*S^j)) =
      x K^(p+4*j)*(H*focus k 1 d (center z S)^j) := by
    rw [map_mul,map_pow,map_mul,map_pow,hg,he',mul_pow,pow_add,pow_mul]
    ring
  have hl : k*(22*d) ≤ 1*176 := by omega
  obtain ⟨u,M,T,h₁,_,h₂,hT,h₃⟩ := hp.gain hm hu hi hv hk₀ (by decide : 0 < 1) hl hw hh
  have hq := (h.reverse_source.centered z).change (by decide) hl hw
  rw [hk',show 1*176-88 = 88 by decide,show 1*264 = 264 by decide] at hq
  rw [hk'] at h₂
  rw [Nat.one_mul,Nat.mul_sub,k.mul_one,hk'] at h₁
  have hk'': k ≤ 4 := by rcases hd with rfl|rfl <;> omega
  refine ha.kill (by omega) hfit (by omega) hq
    (by omega) hT h₂ h₃ ?_
  omega

theorem exterior_kill (g : Roots (back P) b) (he : x K^8 ∣ back P-S^22)
    (hu : i+2*176 < N) (hk : k ≤ 2) (hi : i+11+k/2 < 102+3*k+8*j)
    (hp : Piece (back P) ((y K^k*S^j)*other Q) U V 66 N) (hv : entry V i 65 ≠ 0) : False := by
  obtain ⟨z,m,A,B,hm,_,hz,t,ha,hh⟩ := hp.pole (by decide) (by omega : i < N) hv
  rcases g.either (h.table.monic.invert h.table.first) hz hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine h.enter (k := 2) (d := 2) hz (by decide) rfl he
      (H := y K^k) (p := 2*k) ?_ hu (by omega) t ha hh
    simp [zoom,center,mul_pow,pow_mul]
  exact h.enter (k := 4) (d := 1) hz (by decide) rfl he
    (p := 0) (by rw [pow_zero,one_mul]) hu (by omega) t ha hh

theorem exterior (g : Roots (back P) b) : ∃ α β, Tests P Q b α β := by
  obtain ⟨α,β,hS⟩ := approximate h g
  refine ⟨α,β,?_⟩
  intro i j k hk hi
  obtain ⟨hl,hr⟩ := mirror_weights (d := 3) (mirrored b α β).1 k j
  let G := y K^k*cubic b α β^j
  have hq : Level (dir 1 ↑(3:ℕ)) Q 99 := h.table.second
  obtain ⟨T,t⟩ := table h.table.monic (by decide) (by decide : 0 < 3) h.table.first
    (n := k+j*3+99) (Q := G*Q) (by rw [Nat.cast_add,add_mul]; exact hl.mul hq)
  refine ⟨_,t.forward 1024,?_⟩
  by_contra hn
  have hb := t.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_idx,dir_zero,dir_one,mul_one] at hb
  have hu : i+65*3 ≤ (k+j*3+99)*3 := by exact_mod_cast hb
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hv := t.reverse (u+2*176+1)
  have hp : invert 3 (k+j*3+99) (G*Q) = invert 3 (k+j*3) G*other Q := by
    unfold invert
    rw [Nat.cast_add,add_mul]
    exact hl.reindex_mul hq 1
  rw [hp,show invert 3 (k+j*3) G = y K^k*mirror b α β^j by
    rw [show G = y K^k*cubic b α β^j from rfl,hr,(mirrored b α β).2]] at hv
  exact h.exterior_kill g hS (Nat.lt_succ_self _) hk (by omega) hv
    ((t.reverse_entry (i := i) (u := u) (by omega)).trans_ne hn)

theorem tests :
    ∃ U V R, Sheet U V R f J ∧ ∃ b c d : K, Tests U V b c d := by
  obtain ⟨U,V,R,e,hg⟩ := h.choose
  refine ⟨U,V,R,e,?_⟩
  rcases hg with hh|⟨hz,b,hb,hb'⟩
  · obtain ⟨α,hα⟩ := e.straight_tests hh
    exact ⟨0,α,0,hα⟩
  exact ⟨-b,e.exterior ⟨hz,neg_ne_zero.mpr hb,by simpa using hb'⟩⟩

end Sheet

end J2.Orbit363
