module

public import J2.Transfer.Turn
public import J2.Local.Transport
public import J2.Residue.Basic

/-! # The same horizontal row at a shifted point and its first lower face -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}

theorem rebase (h : Layer a b F Q B g) (D : ℤ) :
    Layer a b D Q (B+b*(D-F)) g := by
  exact ⟨by rw [show B+b*(D-F)-b*D = B-b*F by ring]; exact h.top,
    by rw [show B+b*(D-F)-b*D = B-b*F by ring]; exact h.row⟩

theorem translate (h : Layer 0 1 F Q B g) (hy : border V = X+C z) :
    Layer 0 1 F (subst (x K) V Q) B (g.comp (X+C z)) := by
  have hh : B ≤ F := by
    have := h.top.le (bound_horizontal Q)
    omega
  let n := (F-B).toNat
  have hn : (n:ℤ) = F-B := Int.toNat_of_nonneg (by omega)
  have hw : x K^n ∣ Q := by
    apply x_pow_dvd
    intro m hm
    have := h.top.bound m hm
    rw [wt_inward] at this
    omega
  obtain ⟨U,hU⟩ := hw
  have hb := h.row
  have hx := (layer_x_pow (K := K) 0 1 n)
  have ht := hx.top.bound
  have he : B-1*F = 0-1*(n:ℤ)+0 := by omega
  rw [hU,he,ht.face_mul (bound_horizontal U),map_mul,hx.row,one_mul,← border_eq_col] at hb
  have h₀ : border (subst (x K) V U) = g.comp (X+C z) := by rw [border_subst,hb,hy]
  have hg := mt (comp_X_add_C_eq_zero_iff (t := z)).mp (h.ne (by decide))
  rw [hU,map_mul,map_pow,subst_x]
  exact (layer_border h₀ hg B).pad hh

/-- One weighted expansion from a root of the common initial polynomial. -/
structure Ray (P : Plane K) (E c : ℤ) (f : K[X]) where
  z : K
  Y : Plane K
  shift : border Y = X+C z
  unit : MvPolynomial.pderiv 1 Y = 1
  a : ℤ
  b : ℤ
  A : ℤ
  d : ℤ
  p : K[X]
  ap : 0 < a
  bp : 0 < b
  pos : 0 < A
  ep : 0 < E
  row : Layer a b E (subst (x K) Y P) A p
  height : A = b*E-a*p.natDegree
  degree : 0 < p.natDegree
  order : f.rootMultiplicity z = p.natDegree
  mixed : ∀ t, p.rootMultiplicity t ≠ p.natDegree
  clock : d = b*c-a
  high : A*c < E*d
  dp : 0 < d

namespace Ray
variable (h : Ray P E c f)

abbrev pull := subst (x K) h.Y

def Tracks (Q : Plane K) (F B : ℤ) : Prop :=
  ∃ G g, Layer h.a h.b F (h.pull Q) G g ∧ E*G = h.A*B ∧ RowRel h.A G h.p g

theorem Tracks.prod {h : Ray P E c f} (t : h.Tracks Q F B) (u : h.Tracks W D G) :
    h.Tracks (Q*W) (F+D) (B+G) := by
  obtain ⟨_,_,ht,he,hr⟩ := t
  obtain ⟨_,_,hu,hf,hs⟩ := u
  unfold Tracks
  rw [map_mul]
  exact ⟨_,_,ht.mul hu,by linear_combination he + hf,hr.mul hs⟩

theorem Tracks.power {h : Ray P E c f} (t : h.Tracks Q F B) (n : ℕ) :
    h.Tracks (Q^n) (n*F) (n*B) := by
  obtain ⟨_,_,ht,he,hr⟩ := t
  unfold Tracks
  rw [map_pow]
  exact ⟨_,_,ht.pow n,by linear_combination (n:ℤ)*he,hr.pow n⟩

theorem Tracks.scale {h : Ray P E c f} (t : h.Tracks Q F B) (hu : u ≠ 0) :
    h.Tracks (MvPolynomial.C u*Q) F B := by
  obtain ⟨_,_,ht,he,hr⟩ := t
  unfold Tracks pull
  rw [map_mul,subst_C]
  exact ⟨_,_,ht.C_mul hu,he,hr.C_mul u⟩

theorem Tracks.pad {h : Ray P E c f} (t : h.Tracks Q F B) (hl : F ≤ T) :
    h.Tracks (x K^(T-F).toNat*Q) T B := by
  obtain ⟨_,_,ht,he,hr⟩ := t
  unfold Tracks pull
  rw [map_mul,map_pow,subst_x]
  exact ⟨_,_,ht.pad hl,he,hr⟩

theorem tracks_const (n : ℕ) : h.Tracks (x K^n) n 0 := by
  unfold Tracks pull
  rw [map_pow,subst_x]
  exact ⟨_,_,layer_x_pow _ _ _,by ring,by simpa using rowRel_C h.A h.p 1⟩

end Ray

end J2.Small360
