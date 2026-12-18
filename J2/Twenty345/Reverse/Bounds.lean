module

public import J2.Twenty345.Reverse.Integer

/-! # Outside the two half-integral slopes every nontrivial row is a pure power -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f A : K[X]} {T : ℕ → Plane K}
    {s : Finset K} {m : K → ℕ} {u c : K}
    {w : Weight} {z : K} {r l a d n : ℕ}

theorem above (h : Input P Q R f J) (hx : 0 < w 0)
    (hy : 3*w 0 < 2*w 1) (hp : Level w P 40) : ∃ z : K, PureRow w P 40 z := by
  have ht := top_of_mem hp (vertex h) (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree (vertex h) hx (by omega)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole (E := 10) (F := 15) (n := 21) (c := 4)
    h.equation h.jn (by decide) (vertex h) (by decide) (by decide) hx (by omega) (by omega) hp hh
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq hdeg)
    (fun hv => hh ⟨z,full_multiplicity hf hdeg hv⟩)
  have hd := orders h hx (by omega) (by omega) hp z
  have he : (faceCol w (↑(40:ℕ)*w 1) P).rootMultiplicity z = 20 := by
    simp only [Nat.cast_ofNat] at hz hlt ⊢
    omega
  rw [he] at hdiv
  have := Int.le_of_dvd (by omega) hdiv
  omega

theorem between (h : Input P Q R f J) (hx : 0 < w 0)
    (hy : w 0 < 4*w 1) (hu : w 1 ≤ 6*w 0) (hp : Level w P 40)
    (hv : ¬ w 0 ∣ 2*w 1) : MonoRow w P 40 := by
  have ht := top_of_mem hp (vertex h) (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree (vertex h) hx (by omega)
  have hh : (faceCol w (↑(40:ℕ)*w 1) P).rootMultiplicity 0 = 40 := by
    apply le_antisymm ((order_le_degree _ _).trans_eq hdeg)
    by_contra! hz
    obtain ⟨a,_,ha,ha'⟩ := (no_half_gap hv).order_at_zero hf (hz.trans_eq hdeg.symm)
    have hd := orders h hx hy hu hp a
    simp only [Nat.cast_ofNat] at ha ha' hdeg
    have := Nat.le_of_dvd ha hd
    omega
  have hc : PureCorner w P 0 40 0 := by
    simpa [PureCorner,wt_idx] using full_multiplicity hf hdeg hh
  simpa [MonoCorner,MonoRow,wt_idx] using pure_corner_zero hx.ne' hc

theorem lower (h : Input P Q R f J) (hl : 2 ≤ l) (hu : l ≤ 6) (hp : Level (dir 1 l) P 40) :
    ∃ U V W, Input U V W f J ∧ Level (dir 1 2) U 40 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,hp⟩
  | succ k hk ih =>
    obtain ⟨z,hz⟩ := above h (w := dir 1 (k+1:ℕ)) (by simp)
      (by rw [dir_zero,dir_one];omega) hp
    obtain ⟨hb,hf⟩ := hz.translate hp (by simp) (n := k+1) (by simp)
    have g := shift h (by omega : 0 < k+1) hu z
    refine ih g (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h₁
    apply above g _ _ h₁
    · simp [blend];omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (2:ℤ) ≤ k := by omega
    nlinarith

theorem cap (h : Input P Q R f J) :
    ∃ U V W, Input U V W f J ∧ Level (dir 2 3) U 40 := by
  obtain ⟨U,V,W,g,hp⟩ := lower h (l := 6) (by decide) le_rfl h.table.first
  obtain ⟨z,hz⟩ := above g (w := dir 1 2) (by decide) (by decide) hp
  obtain ⟨hb,hf⟩ := hz.translate hp (by decide) (n := 2) rfl
  refine ⟨_,_,_,shift g (by decide : 0 < 2) (by decide) z,?_⟩
  have hh := (hf.top (dir 2 3)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb',d,hd,hlt⟩ := hb.next hh hn
  let v := blend (dir 1 2) (dir 2 3) u t
  have hx : v 0 = u+2*t := by simp [v,blend]; ring
  have hy : v 1 = 2*u+3*t := by simp [v,blend]; ring
  rw [show u*(↑(40:ℕ)*dir 1 2 1)+t*(↑(40:ℕ)*dir 2 3 1) = ↑(40:ℕ)*v 1 by
    rw [hy]; simp; ring] at hb' hd
  have hm := between (shift g (by decide : 0 < 2) (by decide) z)
    (w := v) (by omega) (by omega) (by omega) hb' (by
      rintro ⟨k,hk⟩
      have h₁ : 3 < k := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ v 0 by omega)
      have h₂ : k < 4 := lt_of_mul_lt_mul_left (by omega) (show 0 ≤ v 0 by omega)
      omega)
  rw [hm.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

end J2.Twenty345.Reverse
