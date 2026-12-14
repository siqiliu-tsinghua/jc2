module

public import J2.Seventeen.Outside.Angles

/-! # Lowering the upper weights by integral shears -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

def cutoff (m : ℕ) : ℤ := if m = 21 then 10 else 11

namespace Column
variable [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
variable (hm : m = 21 ∨ m = 24)
include h hm

theorem upper (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P (2*m)) :
    ∃ z : K, PureRow w P (2*m) z := by
  obtain ⟨a,b,c,ha,hb,hc,hco,h₁,h₂,hl,he⟩ := reduce_level hx (hx.trans hy) hp
  have hab : b < a := by
    rw [h₁,h₂] at hy
    exact_mod_cast lt_of_mul_lt_mul_left hy hc.le
  have hh := h.multiple
  have r := h.frame ha hb hco (by nlinarith) hl
  by_cases hh : ∃ z, (edge m P a b).rootMultiplicity z = (2*m)
  · obtain ⟨z,hz⟩ := hh
    refine ⟨z,full_multiplicity ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne hx.ne')
      (hp.faceCol_degree h.vertex hx (hx.trans hy)) ?_⟩
    rw [he,hz]
  have hh := (h.slopes hm r (by nlinarith) (not_exists.mp hh)).1
  unfold Allowed at hh
  omega

omit hm [CharZero K] [IsAlgClosed K] in
theorem shift (hi : 0 < i) (hu : i ≤ γ) (z : K) :
    Column m γ (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q)
      (subst (x K) (shiftY i z) R) H J := ⟨h.shear hi hu z,h.root,h.light,h.multiple⟩

theorem lower (hi : 1 ≤ i) (hu : i ≤ γ) (hp : Level (dir 1 i) P (2*m)) :
    ∃ U V W, Column m γ U V W H J ∧ Level (dir 1 1) U (2*m) := by
  induction i,hi using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,R,h,by simpa using hp⟩
  | succ i hi ih =>
    obtain ⟨z,hz⟩ := h.upper hm (by simp) (by simp; omega) hp
    obtain ⟨hl,hmono⟩ := hz.translate hp (by simp) (n := i+1) (by simp)
    have g := h.shift (by omega) hu z
    apply ih g (by omega)
    apply advance (v := dir 1 i) hl hmono (by have := h.multiple; omega) (by simp) rfl (by simp)
    intro u t hu' ht hh
    apply g.upper hm _ _ hh
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have : (1:ℤ) ≤ i := by omega
    nlinarith

theorem lesser (hp : Level (dir 1 1) P (2*m)) (hf : MonoRow (dir 1 1) P (2*m)) :
    Level (dir (cutoff m) 3) P (2*m) ∨ ∃ a b, Frame m P a b ∧ a < b ∧ Allowed m a b ∧
      (edge m P a b).rootMultiplicity 0 < (2*m) := by
  by_cases hb : Level (dir (cutoff m) 3) P (2*m)
  · exact Or.inl hb
  right
  have hh := (hf.top (dir (cutoff m) 3)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  obtain ⟨u,t,hu,ht,hb',d,hd,hlt⟩ := hp.next hh hb
  let y := blend (dir 1 1) (dir (cutoff m) 3) u t
  have hx : 0 < y 0 := by rcases hm with rfl|rfl <;> norm_num [y,blend,cutoff] <;> omega
  have hy : 0 < y 1 := by rcases hm with rfl|rfl <;> norm_num [y,blend,cutoff] <;> omega
  have he : y 1 < y 0 := by rcases hm with rfl|rfl <;> norm_num [y,blend,cutoff] <;> omega
  have he' : 12*y 0 < (↑(2*m:ℕ):ℤ)*y 1 := by rcases hm with rfl|rfl <;> norm_num [y,blend,cutoff] <;> omega
  rw [show u*(↑(2*m:ℕ)*dir 1 1 1)+t*(↑(2*m:ℕ)*dir (cutoff m) 3 1) =
    ↑(2*m:ℕ)*y 1 by simp [y,blend]; ring] at hb' hd
  have hn : (faceCol y (↑(2*m:ℕ)*y 1) P).rootMultiplicity 0 ≠ (2*m) := by
    intro hz
    have hm := zero_mono hb' h.vertex hx hy hz
    rw [hm.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a,b,c,ha,hb,hc,hco,h₁,h₂,hl,hf⟩ := reduce_level hx hy hb'
  rw [hf] at hn
  rw [h₁,h₂] at he he'
  have hab : a < b := by exact_mod_cast lt_of_mul_lt_mul_left he hc.le
  have hw : 12*b < 2*m*a := by
    rw [mul_left_comm 12,mul_left_comm (↑(2*m:ℕ):ℤ)] at he'
    exact_mod_cast lt_of_mul_lt_mul_left he' hc.le
  have r := h.frame ha hb hco hw hl
  refine ⟨a,b,r,hab,(h.slopes hm r hw ?_).1,lt_of_le_of_ne
    ((order_le_degree _ 0).trans_eq r.degree) hn⟩
  intro z hz
  by_cases ht : z = 0
  · exact hn (ht ▸ hz)
  have hmass := ((primitive_gaps (m := m) (P := P) hco).order_bound ht).trans_eq r.degree
  rw [hz] at hmass
  rcases hm with rfl|rfl <;> norm_num at hmass <;> omega

end Column

def Position (m : ℕ) (P : Plane K) : Prop :=
  Level (dir (cutoff m) 3) P (2*m) ∨
  (Frame m P 1 1 ∧ (edge m P 1 1).rootMultiplicity 0 = (2*m-12)) ∨
  (Frame m P 1 2 ∧ (edge m P 1 2).rootMultiplicity 0 < (2*m)) ∨
  Frame m P 1 3 ∨ (Frame m P 2 3 ∧ (edge m P 2 3).rootMultiplicity 0 < (2*m)) ∨
  (Frame m P 2 5 ∧ (edge m P 2 5).rootMultiplicity 0 < (2*m)) ∨
  (m = 24 ∧ Frame m P 3 5 ∧ (edge m P 3 5).rootMultiplicity 0 < (2*m)) ∨
  (m = 24 ∧ Frame m P 2 7 ∧ (edge m P 2 7).rootMultiplicity 0 < (2*m))

namespace Column
variable [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
variable (hm : m = 21 ∨ m = 24)
include h hm

theorem position (hg : 1 ≤ γ) (hp : Level (dir 1 1) P (2*m)) :
    ∃ U V W, Column m γ U V W H J ∧ Position m U := by
  have r := h.frame (by decide : 0 < 1) (by decide : 0 < 1)
    (by decide) (by have := h.multiple; omega) hp
  by_cases hs : ∃ z, (edge m P 1 1).rootMultiplicity z = (2*m)
  · obtain ⟨z,hz⟩ := hs
    have hh : PureRow (dir 1 1) P (2*m) z := full_multiplicity r.ne r.degree hz
    obtain ⟨hl,hmono⟩ := hh.translate hp (by decide) (n := 1) rfl
    have g := h.shift (by decide) hg z
    refine ⟨_,_,_,g,?_⟩
    rcases g.lesser hm hl hmono with he|⟨a,b,hf,hab,ha,ho⟩
    · exact Or.inl he
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨he,rfl,rfl⟩|⟨he,rfl,rfl⟩
    · contradiction
    · exact .inr (.inr (.inl ⟨hf,ho⟩))
    · exact .inr (.inr (.inr (.inl hf)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨hf,ho⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hf,ho⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨he,hf,ho⟩))))))
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨he,hf,ho⟩))))))
  obtain ⟨z,hz,hd⟩ := (h.slopes hm r (by have := h.multiple; omega) (not_exists.mp hs)).2
  have hlt := lt_of_le_of_ne ((order_le_degree _ z).trans_eq r.degree) (not_exists.mp hs z)
  have h₀ : (edge m P 1 1).rootMultiplicity z = (2*m-12) := by rcases hm with rfl|rfl <;> omega
  have g := h.shift (by decide) hg z
  have hl := hp.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) z)
  refine ⟨_,_,_,g,.inr (.inl ⟨g.frame (by decide) (by decide) (by decide) (by have := g.multiple; omega) hl,?_⟩)⟩
  simp only [edge,Nat.cast_one,mul_one] at hz h₀ ⊢
  have hn : (faceCol (dir 1 1) (↑(2*m:ℕ)) P).rootMultiplicity (0+z) ≠ 0 := by rw [zero_add]; exact hz.ne'
  exact (OuterOrders.diagonal_shift (z := 0) hp z hn).trans (by rw [zero_add]; exact h₀)

end Column

end J2.Seventeen
