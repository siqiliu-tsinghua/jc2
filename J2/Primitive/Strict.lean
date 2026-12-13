module

public import J2.Primitive.Stop
public import J2.Local.Terminal

/-! # True splits cannot occur below the critical slope of a primitive row -/

@[expose] public section
noncomputable section
namespace J2
open Primitive

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {r s D c k a b d e : ℕ}

theorem Chart.rigid_cut (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d)
    (hH : Split P Q H r s k a b) (hc : c < (r+s)*D) (hp : Rigid r D (border P)) :
    ∃ z : K, (col H).rootMultiplicity z = k := by
  obtain ⟨J,hj⟩ := h.layer_source a b
  obtain ⟨J₀,hj₀⟩ := h.layer_source 0 1
  have hf := u.layer h.first t.first
  have hg := u.layer h.second t.second
  simp only [Nat.cast_mul,Nat.cast_one,Nat.cast_zero,one_mul] at hf hg hj hj₀
  have hf₀ := layer_border rfl h.first.ne ((r:ℤ)*D)
  have hg₀ := layer_border rfl h.second.ne ((s:ℤ)*D)
  have hor := hf₀.rel hg₀ hj₀ (by
    have he : (c:ℤ) < ((r:ℤ)+s)*D := by exact_mod_cast hc
    rw [add_mul] at he
    omega)
  have hu := u.source_int
  have hir := hf.rel hg hj (by
    have he : (e:ℤ) < ((r:ℤ)+s)*d := by exact_mod_cast hlt
    rw [add_mul] at he
    omega)
  have hr := h.rp
  have hs := h.sp
  have hb : 0 < (b:ℤ) := Nat.cast_pos.mpr t.bp
  have hd : 0 < (d:ℤ) := Nat.cast_pos.mpr u.dp
  obtain ⟨R,hR,hj'⟩ := eliminate hr hs h.coprime (Nat.cast_pos.mpr h.dp) hd
    (Nat.cast_pos.mpr h.cp) hf₀ hg₀ hj₀ hor hp hf hg hj (hg₀.pow r) le_rfl
    (start hg₀ hj₀ hr) (start hg hj hr)
  have hrn : R ≠ 0 := by
    intro hz
    rw [hz] at hj'
    exact hj'.top.nonzero (by simp [localJac,radial])
  obtain ⟨B,v,hv⟩ := layer_exists a b ((r:ℤ)*(s*D)) hrn
  have hbnd := horizontal hv hb hR
  let m := ((r:ℤ)-1)*s
  have hh : (d:ℤ) < e*(k:ℤ) := by
    have hh : (D:ℤ) < c*(k:ℤ) := by exact_mod_cast h.heavy
    rw [u.weight_int,u.source_int]
    linear_combination mul_lt_mul_of_pos_left hh hb
  have hm : ((r:ℤ)-1)*(s*d)+b*c = m*d+e+a := by
    unfold m
    linear_combination -hu
  rw [hm] at hj'
  have ht := ((hir.pow (r-1)).mul (rowRel_C _ _ J)).C_mul (r:K)
  rw [add_zero,Nat.cast_sub hr,Nat.cast_one,← mul_assoc] at ht
  obtain ⟨α,β,hα,hβ,h₁,_⟩ := hH.powers
  have hdeg : ((col (front P (r*k) a b)).natDegree:ℤ) = (r:ℤ)*k := by
    rw [h₁,map_mul,map_pow,col_C,Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,
      hH.degree t.bp,Nat.cast_mul]
  have hw : B+(a:ℤ)*v.natDegree ≤ (m-r)*(d+a*k)+(e+a) := by
    unfold m
    rw [u.weight_int,u.source_int]
    linear_combination hbnd
  obtain ⟨z,hz⟩ := stop hf hv hj' ht hdeg hb (Nat.cast_pos.mpr t.ap) hd
    (Nat.cast_pos.mpr u.ep) (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr h.kp) hh hw
  rw [h₁,map_mul,map_pow,col_C,Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero r (hH.col_ne t.bp))),
    Polynomial.rootMultiplicity_C,zero_add,order_pow (hH.col_ne t.bp),
    Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,hH.degree t.bp] at hz
  exact ⟨z,Nat.mul_left_cancel hr hz⟩

theorem Chart.rigid_terminal (h : Chart P Q r s D c k) (hc : c < (r+s)*D)
    (hp : Rigid r D (border P)) :
    ∃ U V : Plane K, ∃ a b d e : ℕ, Shifts r s c k P Q U V ∧
      Chart U V r s D c k ∧ Tie U V r s k a b ∧ Cut r s D c k a b d e ∧
      e = (r+s)*d ∧ (b ∣ r ∨ b ∣ s) := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,hH,hm⟩⟩ := h.resolve
  · exact ⟨U,V,a,b,d,e,path,h',t,u,he,h'.critical t u he⟩
  · obtain ⟨z,hz⟩ := h'.rigid_cut t u hlt hH hc (by rw [path.border_eq.1]; exact hp)
    exact (hm z hz).elim

theorem Chart.rigid_test (h : Chart P Q r s D c k) (hc : c < (r+s)*D)
    (hp : Rigid r D (border P)) : Sieve.terminal r s D c k = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u,he,hb⟩ := h.rigid_terminal hc hp
  exact u.terminal he hb h.bound (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp)

end J2
