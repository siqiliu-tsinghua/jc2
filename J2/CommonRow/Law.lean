module

public import J2.CommonRow.First

/-! # A uniform first-column law up to and including the source -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s D H d t u n i j k l a b m : ℕ} {z p q J : K}

/-- The degree identity survives at the source index. The individual order
identities apply only strictly before it. -/
structure Law (D H n : ℕ) (f : K[X]) (i : ℕ) (g : K[X]) : Prop where
  bound : i ≤ n
  degree : D*g.natDegree+i*f.natDegree = H*f.natDegree
  orders : i < n → ∀ z : K, D*g.rootMultiplicity z+i*f.rootMultiplicity z =
      H*f.rootMultiplicity z

theorem scaled_rel (D r t : ℕ) (p q : K) (f : K[X]) :
    RowRel (↑r*↑D) (↑t*↑D) (C p*f^r) (C q*f^t) := by
  apply RowRel.C_mul
  unfold RowRel
  rw [derivative_mul,derivative_C,derivative_pow,derivative_pow]
  push_cast
  rw [map_natCast,map_natCast]
  by_cases hr : r = 0
  · simp [hr]
  by_cases ht : t = 0
  · simp [ht]
  rw [show f^r = f^(r-1)*f by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    show f^t = f^(t-1)*f by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

private theorem remove_factor (hr : 0 < r) {x y : ℕ}
    (he : (r:ℤ)*D*x = (H-(i:ℤ))*↑(r*y:ℕ)) :
    D*x+i*y = H*y := by
  apply Nat.eq_of_mul_eq_mul_left hr
  have hh : (r:ℤ)*(D*x+i*y) = r*(H*y:ℤ) := by
    push_cast at he
    linear_combination he
  exact_mod_cast hh

variable [CharZero K] [IsAlgClosed K]

/-- Apply the local clock to a polynomial in the two components whose
source has a prescribed first column. -/
theorem law (hr : 0 < r) (hd : 0 < D) (hp : p ≠ 0) (hf : f ≠ 0)
    (hz : 0 < f.rootMultiplicity z) (hz' : f.rootMultiplicity z < f.natDegree)
    (hP : border P = C p*f^r)
    (hs : First (localJac (↑r*↑D) H P T) n (C q*f^t))
    (hc : n+t*D < r*D+H) (e : First T i g) : Law D H n f i g := by
  have hpn : C p*f^r ≠ 0 := mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero _ hf)
  have hdeg : (C p*f^r).natDegree = r*f.natDegree := by
    rw [natDegree_C_mul hp,natDegree_pow]
  have hord (w : K) : (C p*f^r).rootMultiplicity w = r*f.rootMultiplicity w := by
    rw [rootMultiplicity_mul hpn,rootMultiplicity_C,zero_add,order_pow hf]
  have hpos : 0 < (C p*f^r).natDegree := hdeg.symm ▸ Nat.mul_pos hr (hz.trans hz')
  have hm := not_full_of_order hpn (z := z) (by rw [hord]; exact Nat.mul_pos hr hz)
    (by rw [hdeg,hord]; exact Nat.mul_lt_mul_of_pos_left hz' hr)
  have hE : 0 < (r:ℤ)*D := by positivity
  have hl := layer_border hP hpn ((r:ℤ)*D)
  have hk := e.layer H
  have hj := hs.layer ((r:ℤ)*D+H)
  have hb := hj.top.le (hl.jac_bound hk)
  have hc' : 0 < (r:ℤ)*D+H-n-t*D := by
    have h : (n:ℤ)+t*D < r*D+(H:ℤ) := by exact_mod_cast hc
    omega
  have hs' := scaled_rel D r t p q f
  have hd' := hl.other_degree hE hpos hm hc' hk hj (by rwa [sub_sub_cancel])
  rw [hdeg] at hd'
  refine ⟨by omega,remove_factor hr hd',fun hi w => ?_⟩
  have ho := (hl.rel hk hj (by omega)).orders hE hpn e.ne hpos w
  rw [hord] at ho
  exact remove_factor hr ho

omit [CharZero K] [IsAlgClosed K] in
/-- A child column bounds the common index even when it starts exactly
at its source. Before the parent source it determines that index. -/
theorem transport {N : ℕ} {F G : K[X]} (hb : 0 < b) (hd : b*D = a*k+d)
    (hk : f.rootMultiplicity z = k) (hk' : F.natDegree = k)
    (e : First T i (g.comp (X+C z))) (e' : First U l G)
    (v : Residue.zoom a b T = x K^(a*(t*k))*U)
    (h : Law D (t*D) n f i g) (h' : Law d (t*d) N F l G) :
    i*d ≤ D*l ∧ (i < n → i*d = D*l) := by
  obtain ⟨h₁,h₂⟩ := e.compare hb v e'
  have he := h'.degree
  rw [hk'] at he
  have hl : i*d ≤ D*l := by
    apply Nat.le_of_mul_le_mul_left _ hb
    linear_combination d*h₁ - a*he - l*hd
  refine ⟨hl,fun hi => le_antisymm hl ?_⟩
  have ho := h.orders hi z
  rw [hk,rootMultiplicity_eq_natTrailingDegree] at ho
  linear_combination D*h₂ + a*ho + i*hd

end J2.CommonRow
