module

public import J2.Poles.Nested
public import J2.Poles.Translate
public import J2.Residue.Select

/-! # A nonzero residue from a child forces the parent down to total degree -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K}
    {k l m n c γ i j r t N : ℕ} {z a b J : K} {A : Plane K → Plane K → Prop}
variable {h d e : ℕ}

/-- Both exterior degrees equal their vertical degrees. At zero there
is one large cluster. All other roots are light. -/
structure ParentColumn (P Q : Plane K) (m n k c γ : ℕ) : Prop where
  kp : 0 < k
  small : k < m
  high : 1 < c
  limit : c ≤ m+n
  gp : 0 < γ
  tp : ∃ R, Table P Q R m n γ
  right : border Q ≠ 0
  root : (border P).rootMultiplicity 0 = k
  light : ∀ z : K, z ≠ 0 → c*(border P).rootMultiplicity z ≤ m
  jac : ∃ J : K, J ≠ 0 ∧ localJac m n P Q = C J*x K^(m+n-c)

namespace ParentColumn
variable (w : ParentColumn P Q m n k c γ)
include w

theorem shear (z : K) (hi : 0 < i) (hi' : i ≤ γ) :
    ParentColumn (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q) m n k c γ := by
  obtain ⟨R,hr⟩ := w.tp
  obtain ⟨J,hJ,hj⟩ := w.jac
  refine ⟨w.kp,w.small,w.high,w.limit,w.gp,⟨_,hr.shear hi' z⟩,
    ?_,?_,?_,J,hJ,?_⟩
  · rw [border_shear _ hi]; exact w.right
  · rw [border_shear _ hi,w.root]
  · rw [border_shear _ hi]; exact w.light
  rw [localJac_subst_y,hj]; simp [shiftY,x,y]

theorem source : Source P Q m n c := by
  obtain ⟨J,_,hj⟩ := w.jac
  exact ⟨J,by rw [← Nat.cast_add,← Nat.cast_sub w.limit,Int.toNat_natCast,hj]⟩

variable [CharZero K] [IsAlgClosed K]

theorem second (hp : Level (dir 1 1) P m) : Level (dir 1 1) Q n := by
  have hm := w.kp.trans w.small
  obtain ⟨R,t⟩ := w.tp
  obtain ⟨J,hn,hj⟩ := w.jac
  have hh : Tall P m c (border P) := by
    refine ⟨Nat.cast_pos.mpr hm,Nat.cast_pos.mpr (by have := w.high;omega),
      layer_border rfl t.monic.border_ne _,not_full_of_order t.monic.border_ne
        (z := 0) (by rw [w.root];exact w.kp) (by rw [w.root,t.monic.border_degree];exact w.small),?_⟩
    rw [t.monic.border_degree,← Nat.cast_mul]
    exact_mod_cast (show m < c*m by simpa using Nat.mul_lt_mul_of_pos_right w.high hm)
  have hg := (hh.outer (layer_border rfl w.right (↑n)) hn
    (by rw [Nat.cast_sub w.limit,Nat.cast_add]) hj).1
  have hv : idx 0 m ∈ P.support := mem_support_iff.mpr
    (by rw [← border_coeff,t.monic.border_top];exact one_ne_zero)
  have hq : Q ≠ 0 := by intro he; exact w.right (by rw [he,map_zero])
  have he : Guides P (↑(m*1:ℕ)) Q (↑(n*1:ℕ)) (↑(n*1:ℕ)) := by simpa using hg
  simpa using he.bound_at hm (by decide) hv hq (by simpa using hp)

theorem lower (t : Table P Q R m n γ) (hi : m+i = n+1)
    (hn : entry R i (m-1) ≠ 0) (g : Nested P Q k l A) (hs : Stable A) :
    ∃ U V, ParentColumn U V m n k c γ ∧ Nested U V k l A ∧ Level (dir 1 1) U m ∧
      border U = border P ∧ border V = border Q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.gp.ne'
  have hm := w.kp.trans w.small
  have hc := w.high
  have h₁ : (↑(d+1:ℕ)-(c:ℤ))*m ≤ ↑(m*d:ℕ) := by
    push_cast
    have hh : (d:ℤ)+1-c ≤ d := by omega
    rw [mul_comm (m:ℤ)]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have h₂ : i+i*d+(m-1)*(d+1) = n*(d+1) := by
    rw [add_comm i,← Nat.mul_succ,← add_mul]
    congr 1
    omega
  have h₃ : ((↑(m*d:ℕ):ℤ)+↑(i*d:ℕ)-↑(n*d:ℕ))*m = ↑(m*d:ℕ) := by
    have hh : (m:ℤ)+i = n+1 := by exact_mod_cast hi
    push_cast
    linear_combination (m:ℤ)*d*hh
  have hl : Level (dir 1 (↑(d+1:ℕ))) P m := t.first
  obtain ⟨U,V,⟨u,v,hf,hg⟩,hU⟩ := t.equality_lower hm w.source (by exact_mod_cast w.limit)
    (G := m*d) (H := n*d) (by rw [Nat.mul_succ,add_comm]) (by rw [Nat.mul_succ,add_comm]) h₁ hn h₂ h₃ (l := 1) (by simp)
    (fun F G => ParentColumn F G m n k c (d+1) ∧ Nested F G k l A ∧
      border F = border P ∧ border G = border Q) ⟨w,g,rfl,rfl⟩
    (fun z hi hj h => ⟨h.1.shear z (by omega) hj,h.2.1.shift hs z hi,
      (border_shear _ (by omega) z).trans h.2.2.1,(border_shear _ (by omega) z).trans h.2.2.2⟩)
    (by omega) le_rfl hl
  exact ⟨U,V,u,v,by simpa using hU,hf,hg⟩

theorem lower_of_child (g : Nested P Q k l A) (hs : Stable A)
    (ha : ∀ {U V}, A U V → AtIndex U V k N j 0 → False)
    (hi : m+i = n+1) (hj : j+l = i+(k-1)) :
    ∃ U V, ParentColumn U V m n k c γ ∧ Nested U V k l A ∧ Level (dir 1 1) U m ∧
      border U = border P ∧ border V = border Q := by
  obtain ⟨R,t⟩ := w.tp
  have hv := (t.forward (k+(l+N)+i+2*m+1)).select_zero w.root w.kp w.small
    (i := i) (by omega) w.source (by
      intro z hz hn
      have hl := w.light z hz
      refine ⟨by exact_mod_cast hl,?_⟩
      rw [show (m:ℤ)+i-n = 1 by omega,one_mul]
      have hh := Nat.mul_lt_mul_of_pos_right w.high hn
      rw [one_mul] at hh
      omega)
  have hn : entry R i (m-1) ≠ 0 := by
    intro h
    rw [h] at hv
    exact g.nonzero ha hv w.kp hj (by omega)
  exact w.lower t hi hn g hs

theorem cap (g : Nested P Q k l A) (hs : Stable A)
    (ha : ∀ {U V}, A U V → AtIndex U V k N j 0 → False)
    (hi : m+i = n+1) (hj : j+l = i+(k-1)) (hd : k+d = m) (he : l+e = n) :
    ∃ U V : Plane K, A U V ∧ Bound (axis 0) U d ∧ Bound (axis 0) V e := by
  obtain ⟨_,_,u,v,hU,_,_⟩ := w.lower_of_child g hs ha hi hj
  exact v.cap hU (u.second hU) hd he

end ParentColumn

end J2.Poles
