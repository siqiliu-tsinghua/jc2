module

public import J2.Local.Transport
public import J2.Local.Corrections
public import J2.Approx.Row
public import J2.Crossing.Direct

/-! # Comparing the first nonzero column before and after a ramified change -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s D H d t u n i j k l a b m : ℕ} {z p q J : K}

/-- The first nonzero column in ascending powers of the local parameter. -/
structure First (T : Plane K) (i : ℕ) (g : K[X]) : Prop where
  ne : g ≠ 0
  eq : ∃ W, T = x K^i * W ∧ border W = g

theorem First.exists_of_ne (h : T ≠ 0) : ∃ i g, First T i g := by
  obtain ⟨i,W,hw,hn⟩ := first_nonzero_row h
  exact ⟨i,_,hn,W,hw,rfl⟩

theorem First.layer (e : First T i g) (E : ℤ) : Layer 0 1 E T (E-i) g := by
  obtain ⟨W,rfl,hW⟩ := e.eq
  have hh := (layer_border hW e.ne (E-i)).pad (show E-i ≤ E by omega)
  rwa [sub_sub_cancel,Int.toNat_natCast] at hh

theorem First.nonzero (e : First T i g) : T ≠ 0 := by
  obtain ⟨W,rfl,hW⟩ := e.eq
  exact mul_ne_zero (pow_ne_zero _ (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) (by
    intro h
    exact e.ne (by rw [← hW,h,map_zero]))

theorem First.entry (e : First T i g) (j : ℕ) : J2.entry T i j = g.coeff j := by
  obtain ⟨W,rfl,rfl⟩ := e.eq
  exact entry_row W i j

theorem First.min (e : First T i g) (hn : J2.entry T j k ≠ 0) : i ≤ j := by
  obtain ⟨W,rfl,_⟩ := e.eq
  exact le_of_not_gt fun hl => hn (entry_x_pow_mul hl W _)

theorem First.pad (e : First T i g) (m : ℕ) : First (x K^m*T) (m+i) g := by
  obtain ⟨W,rfl,hW⟩ := e.eq
  exact ⟨e.ne,W,by rw [pow_add,mul_assoc],hW⟩

theorem First.compare (e : First T i g) (hb : 0 < b)
    (v : zoom a b T = x K^m * U) (e' : First U l h) :
    b*i+a*h.natDegree ≤ m+l ∧ m+l ≤ b*i+a*g.natTrailingDegree := by
  have ht := e'.pad m
  rw [← v] at ht
  constructor
  · have hn := (ht.entry h.natDegree).trans_ne (coeff_natDegree (p := h) ▸
      leadingCoeff_ne_zero.mpr e'.ne)
    obtain ⟨W,hw,_⟩ := e.eq
    rw [hw,map_mul,map_pow,show zoom a b (x K) = x K^b by simp [zoom],← pow_mul,
      ← slice_coeff,slice_x_pow_mul,slice_zoom,← mul_assoc,← pow_add] at hn
    by_contra hh
    exact hn (by rw [coeff_X_pow_mul',ite_eq_right hh])
  · apply ht.min (k := g.natTrailingDegree)
    rw [entry_zoom a hb,e.entry]
    exact coeff_natTrailingDegree_ne_zero.mpr e.ne

theorem First.pos (e : First T i g) (h : border T = 0) : 0 < i := by
  obtain ⟨W,rfl,rfl⟩ := e.eq
  by_contra! hi
  rw [show i = 0 by omega,pow_zero,one_mul] at h
  exact e.ne h

theorem First.unique (e : First T i g) (d : First T j h) : i = j := by
  have he := (e.layer 0).top.unique (d.layer 0).top
  omega

theorem First.subtract (e : First T i g) (ht : i < j) (W : Plane K) (p : K) :
    First (T-MvPolynomial.C p*(x K^j*W)) i g := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_lt ht
  obtain ⟨V,rfl,rfl⟩ := e.eq
  refine ⟨e.ne,V-MvPolynomial.C p*(x K^(l+1)*W),?_,?_⟩
  · rw [add_assoc,pow_add]
    ring
  · simp [zero_pow (Nat.succ_ne_zero l)]

theorem First.cancel (e : First T i g) (hp : g = C p*border W)
    (e' : First (T-MvPolynomial.C p*(x K^i*W)) j h) : i < j := by
  obtain ⟨V,rfl,rfl⟩ := e.eq
  have he : x K^i*V-MvPolynomial.C p*(x K^i*W) = x K^i*(V-MvPolynomial.C p*W) := by ring
  rw [he] at e'
  have hn : V-MvPolynomial.C p*W ≠ 0 := right_ne_zero_of_mul e'.nonzero
  obtain ⟨l,h',hl⟩ := First.exists_of_ne hn
  rw [e'.unique (hl.pad i)]
  exact Nat.lt_add_of_pos_right (hl.pos (by rw [map_sub,map_mul,border_C,hp,sub_self]))

end J2.CommonRow
