module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.GroupTheory.Congruence.Hom

/-!
# Projectivity and simplicial realizations in abelian groups

HTT (2017-04-09), Example 5.5.8.21, printed page 512.
Concrete category Ab: projective P iff its Set-valued covariant Hom preserves
realizations of all simplicial abelian groups; with a Z/2 failure witness.
Uses the actual full ordinal diagram (all monotone maps, identities and
composition); its realization is built by Mathlib's AddCon quotient, then
proved universal. Universes of the groups in the simplicial diagram and P
are independent. The final result uses Mathlib's CategoryTheory.Projective and
PreservesColimitsOfShape on the actual Set-valued coyoneda functor. This
example does not treat arbitrary abelian categories or the subsequent
derived-category comparison.
-/

@[expose] public section

set_option autoImplicit false
open Function

namespace HCF.HTT55821
universe u v w
variable {B : Type u} {Q : Type v} [AddCommGroup B] [AddCommGroup Q]

/-- n-simplices of the Cech nerve of q, in Ab. -/
def Cech (q : B →+ Q) (n : ℕ) : AddSubgroup (Fin (n+1) → B) where
  carrier := { x | ∀ i j, q (x i) = q (x j) }
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i j
    change q (x i + y i) = q (x j + y j)
    rw [map_add, map_add, hx i j, hy i j]
  neg_mem' := by
    intro x hx i j
    change q (-x i) = q (-x j)
    rw [map_neg, map_neg, hx i j]

def pull (q : B →+ Q) {m n : ℕ} (α : Fin (m+1) →o Fin (n+1)) :
    Cech q n →+ Cech q m where
  toFun x := ⟨fun i => x.1 (α i), fun i j => x.2 (α i) (α j)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pull_id (q : B →+ Q) (n : ℕ) :
    pull q (OrderHom.id (α := Fin (n+1))) = AddMonoidHom.id _ := rfl
theorem pull_comp (q : B →+ Q) {l m n : ℕ}
    (α : Fin (l+1) →o Fin (m+1)) (β : Fin (m+1) →o Fin (n+1)) :
    pull q (β.comp α) = (pull q α).comp (pull q β) := rfl

def ev (q : B →+ Q) {n : ℕ} (i : Fin (n+1)) : Cech q n →+ B where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

def aug (q : B →+ Q) (n : ℕ) : Cech q n →+ Q := q.comp (ev q 0)

structure Cone (q : B →+ Q) (A : Type w) [AddCommGroup A] where
  leg : (n : ℕ) → Cech q n →+ A
  natural : ∀ {m n} (α : Fin (m+1) →o Fin (n+1)), (leg m).comp (pull q α) = leg n

def augmentCone (q : B →+ Q) : Cone q Q where
  leg := aug q
  natural := by
    intro m n α
    apply AddMonoidHom.ext
    intro x
    exact x.2 _ _

def vertex (q : B →+ Q) : B →+ Cech q 0 where
  toFun x := ⟨fun _ => x, fun _ _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem vertex_pull (q : B →+ Q) {n : ℕ} (x : Cech q n) (i : Fin (n+1)) :
    pull q (OrderHom.const (Fin 1) i) x = vertex q (x.1 i) := rfl

variable {A : Type w} [AddCommGroup A]
def eval0 {q : B →+ Q} (c : Cone q A) : B →+ A := (c.leg 0).comp (vertex q)

theorem leg_vertex {q : B →+ Q} (c : Cone q A) {n : ℕ} (x : Cech q n) (i : Fin (n+1)) :
    eval0 c (x.1 i) = c.leg n x := by
  have p := congrArg (fun k : Cech q n →+ A => k x) (c.natural (OrderHom.const (Fin 1) i))
  exact p

theorem equalFib {q : B →+ Q} (c : Cone q A) (x y : B) (h : q x = q y) :
    eval0 c x = eval0 c y := by
  let t : Cech q 1 := ⟨fun j => if j = 0 then x else y, by
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, h]⟩
  exact (leg_vertex c t 0).trans (leg_vertex c t 1).symm

theorem colimit {q : B →+ Q} (hq : Surjective q) (c : Cone q A) :
    ∃! k : Q →+ A, ∀ n, k.comp (aug q n) = c.leg n := by
  classical
  let s : Q → B := fun a => (hq a).choose
  have hs (a : Q) : q (s a) = a := (hq a).choose_spec
  let k : Q →+ A := AddMonoidHom.mk' (fun a => eval0 c (s a)) (by
    intro a b
    have h : q (s (a+b)) = q (s a + s b) := by rw [hs, map_add, hs, hs]
    exact (equalFib c _ _ h).trans (map_add _ _ _))
  refine ⟨k, ?_, ?_⟩
  · intro n
    apply AddMonoidHom.ext
    intro x
    exact (equalFib c _ _ (hs (q (x.1 0)))).trans (leg_vertex c x 0)
  · intro y hy
    apply AddMonoidHom.ext
    intro a
    have he := congrArg (fun f : Cech q 0 →+ A => f (vertex q (s a))) (hy 0)
    change y (q (s a)) = eval0 c (s a) at he
    rw [hs] at he
    exact he

def mod2 : ℤ →+ Fin 2 := AddMonoidHom.mk' (fun z => z • (1 : Fin 2)) (fun a b => add_zsmul _ a b)
theorem mod2_surj : Surjective mod2 := by
  intro i
  refine Fin.cases ⟨0, rfl⟩ (fun j => ?_) i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact ⟨1, rfl⟩

theorem zero_int_hom (f : Fin 2 →+ ℤ) : f = 0 := by
  have p : (1:Fin 2) + 1 = 0 := rfl
  have z := f.map_add (1:Fin 2) 1
  rw [p, map_zero] at z
  have z1 : f 1 = 0 := by omega
  apply AddMonoidHom.ext
  intro i
  refine Fin.cases (by simp) (fun j => ?_) i
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact z1

theorem all_legs_zero (n : ℕ) (f : Fin 2 →+ Cech mod2 n) :
    (aug mod2 n).comp f = 0 := by
  have he := zero_int_hom ((ev mod2 0).comp f)
  change mod2.comp ((ev mod2 0).comp f) = 0
  rw [he]
  apply AddMonoidHom.ext
  intro x
  exact mod2.map_zero

theorem id_ne_zero : AddMonoidHom.id (Fin 2) ≠ 0 := by
  intro h
  have e := congrArg (fun f : Fin 2 →+ Fin 2 => f 1) h
  exact (by decide : (1:Fin 2) ≠ 0) e

/-- Two different Set-valued maps out of Hom(P,Q) agreeing on every simplicial leg. -/
theorem hom_cocone_not_jointly_epic :
    ∃ h k : (Fin 2 →+ Fin 2) → Prop,
       h ≠ k ∧ ∀ n (f : Fin 2 →+ Cech mod2 n), h ((aug mod2 n).comp f) = k ((aug mod2 n).comp f) := by
  refine ⟨(fun _ => False), (fun x => x = AddMonoidHom.id _), ?_, ?_⟩
  · intro he
    have hh := congrFun he (AddMonoidHom.id _)
    exact (hh.symm ▸ (rfl : AddMonoidHom.id (Fin 2) = AddMonoidHom.id _))
  · intro n f
    rw [all_legs_zero]
    exact propext ⟨False.elim, fun e => id_ne_zero e.symm⟩

/-- A cocone in Set over the diagram n ↦ Hom(P, Cech(q) n). -/
structure HomCone (P : Type w) [AddCommGroup P] (q : B →+ Q) (T : Type*) where
  leg : (n : ℕ) → (P →+ Cech q n) → T
  natural : ∀ {m n : ℕ} (α : Fin (m+1) →o Fin (n+1)) (f : P →+ Cech q n),
     leg m ((pull q α).comp f) = leg n f

variable {P : Type w} [AddCommGroup P]

def vertexHom (q : B →+ Q) (f : P →+ B) : P →+ Cech q 0 := (vertex q).comp f

theorem hom_leg_vertex {q : B →+ Q} {T : Type*} (c : HomCone P q T)
    {n : ℕ} (f : P →+ Cech q n) (i : Fin (n+1)) :
    c.leg 0 (vertexHom q ((ev q i).comp f)) = c.leg n f :=
  c.natural (OrderHom.const (Fin 1) i) f

def edgeLift {q : B →+ Q} (f g : P →+ B) (h : q.comp f = q.comp g) :
    P →+ Cech q 1 where
  toFun a := ⟨fun j => if j=0 then f a else g a, by
    intro i j
    have h' : q (f a) = q (g a) := DFunLike.congr_fun h a
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj,h']⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    by_cases hi : i=0 <;> simp [hi]
  map_add' a b := by
    apply Subtype.ext
    funext i
    change (if i=0 then f (a+b) else g (a+b)) =
      (if i=0 then f a else g a) + (if i=0 then f b else g b)
    by_cases hi : i=0 <;> simp [hi]

theorem hom_equalFib {q : B →+ Q} {T : Type*} (c : HomCone P q T)
    (f g : P →+ B) (h : q.comp f = q.comp g) :
    c.leg 0 (vertexHom q f) = c.leg 0 (vertexHom q g) :=
  (hom_leg_vertex c (edgeLift f g h) 0).trans (hom_leg_vertex c (edgeLift f g h) 1).symm

/-- The actual image augmentation is universal among cocones in Set. -/
def HomPreservesCech (P : Type w) [AddCommGroup P] (q : B →+ Q) : Prop :=
  ∀ (T : Type (max u v w)) (c : HomCone P q T),
    ∃! k : (P →+ Q) → T, ∀ n (f : P →+ Cech q n), k ((aug q n).comp f) = c.leg n f

theorem homPreservesCech_iff_lifts (q : B →+ Q) :
    HomPreservesCech P q ↔ Surjective (q.comp : (P →+ B) → (P →+ Q)) := by
  classical
  constructor
  · intro hp
    let T := ULift.{max u v w} Bool
    let c : HomCone P q T := ⟨fun _ _ => ⟨true⟩, fun _ _ => rfl⟩
    obtain ⟨k, _, uniq⟩ := hp T c
    let good : (P →+ Q) → T := fun h => ⟨decide (∃ f : P →+ B, q.comp f = h)⟩
    have hon : ∀ n (f : P →+ Cech q n), good ((aug q n).comp f) = c.leg n f := by
      intro n f
      have hl : ∃ y : P →+ B, q.comp y = (aug q n).comp f := ⟨(ev q 0).comp f, rfl⟩
      change ULift.up (decide _) = ULift.up true
      simp [hl]
    have e : good = fun _ => (⟨true⟩ : T) := (uniq good hon).trans (uniq _ (fun _ _ => rfl)).symm
    intro h
    have et := congrArg ULift.down (congrFun e h)
    change decide (∃ f : P →+ B, q.comp f = h) = true at et
    exact of_decide_eq_true et
  · intro hs T c
    let s : (P →+ Q) → (P →+ B) := fun h => (hs h).choose
    have eh (h : P →+ Q) : q.comp (s h) = h := (hs h).choose_spec
    let k : (P →+ Q) → T := fun h => c.leg 0 (vertexHom q (s h))
    refine ⟨k, ?_, ?_⟩
    · intro n f
      exact (hom_equalFib c _ ((ev q 0).comp f) (eh ((aug q n).comp f))).trans
        (hom_leg_vertex c f 0)
    · intro y ey
      funext h
      have he := ey 0 (vertexHom q (s h))
      change y (q.comp (s h)) = k h at he
      simpa only [eh] using he


end HCF.HTT55821

namespace HCF.AbelianRealization
universe u v w
abbrev Ord (n : ℕ) := Fin (n+1)
structure SimpAb where
  X : ℕ → Type u
  ab : ∀ n, AddCommGroup (X n)
  res : ∀ {m n}, (Ord m →o Ord n) → X n →+ X m
  id_res : ∀ n, res (OrderHom.id (α := Ord n)) = AddMonoidHom.id _
  comp_res : ∀ {l m n} (a : Ord l →o Ord m) (b : Ord m →o Ord n),
    res (b.comp a) = (res a).comp (res b)
attribute [instance] SimpAb.ab
variable (D : SimpAb.{u})
def vtx {n : ℕ} (i : Ord n) : D.X n →+ D.X 0 := D.res (OrderHom.const (Ord 0) i)
def degen : D.X 0 →+ D.X 1 := D.res (OrderHom.const (Ord 1) (0 : Ord 0))

theorem vdeg (i : Ord 1) (x : D.X 0) : vtx D i (degen D x) = x := by
  have he : (OrderHom.const (Ord 1) (0 : Ord 0)).comp (OrderHom.const (Ord 0) i) =
    OrderHom.id (α := Ord 0) := by apply OrderHom.ext; funext k; exact @Subsingleton.elim (Fin 1) inferInstance _ _
  have hh := D.comp_res (OrderHom.const (Ord 0) i) (OrderHom.const (Ord 1) (0 : Ord 0))
  rw [he,D.id_res] at hh
  exact (DFunLike.congr_fun hh x).symm

def edgeCon : AddCon (D.X 0) where
  r x y := ∃ e : D.X 1, vtx D 0 e = x ∧ vtx D 1 e = y
  iseqv := {
    refl := fun x => ⟨degen D x, vdeg D 0 x, vdeg D 1 x⟩
    symm := by
      rintro x y ⟨e,hx,hy⟩
      refine ⟨degen D x - e + degen D y, ?_, ?_⟩ <;> simp only [map_add,map_sub,vdeg,hx,hy] <;> simp
    trans := by
      rintro x y z ⟨e,ex,ey⟩ ⟨f,fy,fz⟩
      refine ⟨e - degen D y + f, ?_, ?_⟩ <;> simp only [map_add,map_sub,vdeg,ex,ey,fy,fz] <;> simp
  }
  add' := by
    rintro a b c d ⟨e,ea,eb⟩ ⟨f,fc,fd⟩
    exact ⟨e+f, by rw [map_add,ea,fc], by rw [map_add,eb,fd]⟩

def q : D.X 0 →+ (edgeCon D).Quotient := (edgeCon D).mk'

def fromZero {n : ℕ} (i : Ord n) : Ord 1 →o Ord n where
  toFun j := if j=0 then 0 else i
  monotone' := by
    intro a b hab
    by_cases ha : a=0
    · simp [ha]
    · have hb : b ≠ 0 := by
        intro hb
        subst b
        apply ha
        exact le_antisymm hab (Fin.zero_le a)
      simp [ha,hb]

theorem vtx_naturality {m n : ℕ} (α : Ord m →o Ord n) (i : Ord m) (x : D.X n) :
    vtx D i (D.res α x) = vtx D (α i) x :=
  (DFunLike.congr_fun (D.comp_res (OrderHom.const (Ord 0) i) α) x).symm

theorem vtx_zero {n : ℕ} (i : Ord n) (x : D.X n) : q D (vtx D 0 x) = q D (vtx D i x) := by
  apply (edgeCon D).eq.mpr
  refine ⟨D.res (fromZero i) x, vtx_naturality D _ _ _, ?_⟩
  exact vtx_naturality D _ _ _

def aug {n : ℕ} : D.X n →+ (edgeCon D).Quotient := (q D).comp (vtx D 0)

theorem vtx0 : vtx D (n:=0) 0 = AddMonoidHom.id (D.X 0) := by
  have h : OrderHom.const (Ord 0) (0 : Ord 0) = OrderHom.id := by apply OrderHom.ext; funext k; exact @Subsingleton.elim (Fin 1) inferInstance _ _
  exact (congrArg D.res h).trans (D.id_res _)

theorem aug0 : aug D (n:=0) = q D := by
  unfold aug
  rw [vtx0, AddMonoidHom.comp_id]

structure AbCocone (A : Type v) [AddCommGroup A] where
  leg : (n : ℕ) → D.X n →+ A
  nat : ∀ {m n} (a : Ord m →o Ord n), (leg m).comp (D.res a) = leg n

def augmentation : AbCocone D (edgeCon D).Quotient where
  leg _ := aug D
  nat := by
    intro m n a
    apply AddMonoidHom.ext
    intro x
    change q D (vtx D 0 (D.res a x)) = q D (vtx D 0 x)
    rw [vtx_naturality]
    exact (vtx_zero D _ _).symm

theorem ab_colimit {A : Type v} [AddCommGroup A] (c : AbCocone D A) :
    ∃! k : (edgeCon D).Quotient →+ A, ∀ n, k.comp (aug D (n:=n)) = c.leg n := by
  have hc : edgeCon D ≤ AddCon.ker (c.leg 0) := by
    rintro x y ⟨e,rfl,rfl⟩
    exact (DFunLike.congr_fun (c.nat (OrderHom.const (Ord 0) (0 : Ord 1))) e).trans
        (DFunLike.congr_fun (c.nat (OrderHom.const (Ord 0) (1 : Ord 1))) e).symm
  let k := (edgeCon D).lift (c.leg 0) hc
  refine ⟨k, ?_, ?_⟩
  · intro n
    exact c.nat (OrderHom.const (Ord 0) (0 : Ord n))
  · intro y hy
    apply AddCon.hom_ext
    have h := hy 0
    rw [aug0] at h
    exact h


/-- Lifting along all surjections of abelian groups in the fixed universe. -/
def Projective (P : Type v) [AddCommGroup P] : Prop := ∀ {B Q : Type u}
    [AddCommGroup B] [AddCommGroup Q] (p : B →+ Q), Surjective p →
    Surjective (p.comp : (P →+ B) → (P →+ Q))

structure SetCocone (P : Type v) [AddCommGroup P] (T : Type w) where
  leg : (n : ℕ) → (P →+ D.X n) → T
  nat : ∀ {m n} (α : Ord m →o Ord n) (f : P →+ D.X n), leg m ((D.res α).comp f) = leg n f

def KerPair : AddSubgroup (D.X 0 × D.X 0) where
  carrier := {p | q D p.1 = q D p.2}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change q D (a.1 + b.1) = q D (a.2 + b.2)
    change q D a.1 = q D a.2 at ha
    change q D b.1 = q D b.2 at hb
    rw [map_add,map_add,ha,hb]
  neg_mem' := by
    intro a ha
    change q D (-a.1) = q D (-a.2)
    change q D a.1 = q D a.2 at ha
    rw [map_neg,map_neg,ha]

def endpoints : D.X 1 →+ KerPair D :=
  ((vtx D 0).prod (vtx D 1)).codRestrict _ (fun e => (edgeCon D).eq.mpr ⟨e,rfl,rfl⟩)

theorem endpoints_onto : Surjective (endpoints D) := by
  rintro ⟨⟨a,b⟩,h⟩
  obtain ⟨e,ea,eb⟩ := (edgeCon D).eq.mp h
  exact ⟨e, Subtype.ext (Prod.ext ea eb)⟩

variable {P : Type v} [AddCommGroup P]

theorem identify_lifts (hp : Projective.{u,v} P) {T : Type w} (c : SetCocone D P T)
    (f g : P →+ D.X 0) (h : (q D).comp f = (q D).comp g) : c.leg 0 f = c.leg 0 g := by
  let fg := (f.prod g).codRestrict (KerPair D) (fun a => DFunLike.congr_fun h a)
  obtain ⟨e,he⟩ := hp (endpoints D) (endpoints_onto D) fg
  have ef : (vtx D 0).comp e = f := by
    apply AddMonoidHom.ext
    intro a
    exact congrArg (fun z : KerPair D => z.1.1) (DFunLike.congr_fun he a)
  have eg : (vtx D 1).comp e = g := by
    apply AddMonoidHom.ext
    intro a
    exact congrArg (fun z : KerPair D => z.1.2) (DFunLike.congr_fun he a)
  rw [← ef, ← eg]
  exact (c.nat (OrderHom.const (Ord 0) (0 : Ord 1)) e).trans
     (c.nat (OrderHom.const (Ord 0) (1 : Ord 1)) e).symm

theorem preserves (hp : Projective.{u,v} P) {T : Type w} (c : SetCocone D P T) :
    ∃! k : (P →+ (edgeCon D).Quotient) → T, ∀ n (f : P →+ D.X n),
       k ((aug D).comp f) = c.leg n f := by
  classical
  have hs := hp (q D) AddCon.mk'_surjective
  let s : (P →+ (edgeCon D).Quotient) → (P →+ D.X 0) := fun h => (hs h).choose
  have eh (h : P →+ (edgeCon D).Quotient) : (q D).comp (s h) = h := (hs h).choose_spec
  let k : (P →+ (edgeCon D).Quotient) → T := fun h => c.leg 0 (s h)
  refine ⟨k, ?_, ?_⟩
  · intro n f
    exact (identify_lifts D hp c (s ((aug D).comp f)) ((vtx D 0).comp f) (eh _)).trans
        (c.nat (OrderHom.const (Ord 0) (0 : Ord n)) f)
  · intro y hy
    funext h
    have he := hy 0 (s h)
    rw [aug0, eh] at he
    exact he


/-- The universal property of the image under Hom(P,-), for the computed realization. -/
def PreservesEveryRealization (P : Type v) [AddCommGroup P] : Prop :=
  ∀ (D : SimpAb.{u}) (T : Type (max u v)) (c : SetCocone D P T),
     ∃! k : (P →+ (edgeCon D).Quotient) → T, ∀ n (f : P →+ D.X n),
         k ((aug D).comp f) = c.leg n f

theorem lift_canonical (hP : PreservesEveryRealization.{u,v} P) :
    Surjective ((q D).comp : (P →+ D.X 0) → (P →+ (edgeCon D).Quotient)) := by
  classical
  let T := ULift.{max u v} Bool
  let c : SetCocone D P T := ⟨fun _ _ => ⟨true⟩, fun _ _ => rfl⟩
  obtain ⟨k, _, uniq⟩ := hP D T c
  let good : (P →+ (edgeCon D).Quotient) → T :=
    fun h => ⟨decide (∃ f : P →+ D.X 0, (q D).comp f = h)⟩
  have hon : ∀ n (f : P →+ D.X n), good ((aug D).comp f) = c.leg n f := by
    intro n f
    have hl : ∃ y : P →+ D.X 0, (q D).comp y = (aug D).comp f := ⟨(vtx D 0).comp f, rfl⟩
    change ULift.up (decide _) = ULift.up true
    simp [hl]
  have e : good = fun _ => (⟨true⟩ : T) := (uniq good hon).trans (uniq _ (fun _ _ => rfl)).symm
  intro h
  have et := congrArg ULift.down (congrFun e h)
  change decide (∃ f : P →+ D.X 0, (q D).comp f = h) = true at et
  exact of_decide_eq_true et

def cechDiagram {B Q : Type u} [AddCommGroup B] [AddCommGroup Q] (p : B →+ Q) : SimpAb.{u} where
  X n := HCF.HTT55821.Cech p n
  ab _ := inferInstance
  res := HCF.HTT55821.pull p
  id_res := HCF.HTT55821.pull_id p
  comp_res := HCF.HTT55821.pull_comp p

theorem projective_iff_preserves : Projective.{u,v} P ↔ PreservesEveryRealization.{u,v} P := by
  constructor
  · exact fun hp D _ c => preserves D hp c
  · intro hp B Q _ _ p hep h
    let X := cechDiagram p
    let c : AbCocone X Q := {
      leg := HCF.HTT55821.aug p
      nat := (HCF.HTT55821.augmentCone p).natural }
    obtain ⟨r,hr,_⟩ := ab_colimit X c
    let z : HCF.HTT55821.Cone p (edgeCon X).Quotient :=
      ⟨fun n => aug X (n:=n), (augmentation X).nat⟩
    obtain ⟨s,hs,_⟩ := HCF.HTT55821.colimit hep z
    have h0 := hr 0
    have k0 := hs 0
    change s.comp (HCF.HTT55821.aug p 0) = aug X (n:=0) at k0
    change r.comp (aug X (n:=0)) = HCF.HTT55821.aug p 0 at h0
    rw [aug0] at k0 h0
    have rs (a : Q) : r (s a) = a := by
      obtain ⟨b,rfl⟩ := hep a
      let t := HCF.HTT55821.vertex p b
      have i := DFunLike.congr_fun k0 t
      have j := DFunLike.congr_fun h0 t
      change s (p b) = q X t at i
      change r (q X t) = p b at j
      exact (congrArg r i).trans j
    obtain ⟨g,hg⟩ := lift_canonical X hp (s.comp h)
    refine ⟨(HCF.HTT55821.ev p 0).comp g, ?_⟩
    apply AddMonoidHom.ext
    intro a
    have i := DFunLike.congr_fun hg a
    have j := DFunLike.congr_fun h0 (g a)
    change q X (g a) = s (h a) at i
    exact j.symm.trans ((congrArg r i).trans (rs (h a)))


end HCF.AbelianRealization

namespace HCF.AbelianRealization
open CategoryTheory CategoryTheory.Limits Opposite
universe u
def ofMathlib (F : SimplicialObject AddCommGrpCat.{u}) : SimpAb.{u} where
  X n := F.obj (op (.mk n))
  ab _ := inferInstance
  res a := (F.map (SimplexCategory.mkHom a).op).hom
  id_res n := congrArg AddCommGrpCat.Hom.hom (F.map_id (op (.mk n)))
  comp_res a b := congrArg AddCommGrpCat.Hom.hom (F.map_comp (SimplexCategory.mkHom b).op (SimplexCategory.mkHom a).op)

def abOfCocone {F : SimplicialObject AddCommGrpCat.{u}} (c : Cocone F) :
  AbCocone (ofMathlib F) c.pt where
  leg n := (c.ι.app (op (.mk n))).hom
  nat a := congrArg AddCommGrpCat.Hom.hom (c.w (SimplexCategory.mkHom a).op)

def mathlibCocone (F : SimplicialObject AddCommGrpCat.{u}) : Cocone F where
  pt := AddCommGrpCat.of (edgeCon (ofMathlib F)).Quotient
  ι := {
    app x := AddCommGrpCat.ofHom (aug (ofMathlib F) (n:=x.unop.len))
    naturality := by
      intro x y f
      apply AddCommGrpCat.hom_ext
      exact (augmentation (ofMathlib F)).nat f.unop.toOrderHom }

noncomputable def abIsColimit (F : SimplicialObject AddCommGrpCat.{u}) : IsColimit (mathlibCocone F) where
  desc c := AddCommGrpCat.ofHom (Classical.choose (ab_colimit (ofMathlib F) (abOfCocone c)))
  fac c j := by
    apply AddCommGrpCat.hom_ext
    exact (Classical.choose_spec (ab_colimit (ofMathlib F) (abOfCocone c))).1 j.unop.len
  uniq c m hm := by
    apply AddCommGrpCat.hom_ext
    refine (Classical.choose_spec (ab_colimit (ofMathlib F) (abOfCocone c))).2 m.hom ?_
    intro n
    exact congrArg AddCommGrpCat.Hom.hom (hm (op (.mk n)))

def setOfCocone {F : SimplicialObject AddCommGrpCat.{u}} {P : AddCommGrpCat.{u}}
    (c : Cocone (F ⋙ coyoneda.obj (op P))) : SetCocone (ofMathlib F) P c.pt where
  leg n f := c.ι.app (op (.mk n)) (AddCommGrpCat.ofHom f)
  nat a f := congrArg (fun g => TypeCat.Hom.hom g (AddCommGrpCat.ofHom f)) (c.w (SimplexCategory.mkHom a).op)

noncomputable def homIsColimit (F : SimplicialObject AddCommGrpCat.{u}) (P : AddCommGrpCat.{u})
    (hp : Projective.{u,u} P) :
    IsColimit ((coyoneda.obj (op P)).mapCocone (mathlibCocone F)) where
  desc c := TypeCat.ofHom (fun h => (Classical.choose (preserves (ofMathlib F) hp (setOfCocone c))) h.hom)
  fac c j := by
    apply ConcreteCategory.hom_ext
    intro f
    exact (Classical.choose_spec (preserves (ofMathlib F) hp (setOfCocone c))).1 j.unop.len f.hom
  uniq c m hm := by
    apply ConcreteCategory.hom_ext
    intro f
    have he := (Classical.choose_spec (preserves (ofMathlib F) hp (setOfCocone c))).2
        (fun h => m (AddCommGrpCat.ofHom h)) (by
      intro n g
      exact congrArg (fun k => TypeCat.Hom.hom k (AddCommGrpCat.ofHom g)) (hm (op (.mk n))))
    exact congrFun he f.hom

theorem preservesShapes (P : AddCommGrpCat.{u}) (hp : Projective.{u,u} P) :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone (abIsColimit F) (homIsColimit F P hp)


def toMathlib (D : SimpAb.{u}) : SimplicialObject AddCommGrpCat.{u} where
  obj x := AddCommGrpCat.of (D.X x.unop.len)
  map f := AddCommGrpCat.ofHom (D.res f.unop.toOrderHom)
  map_id j := congrArg AddCommGrpCat.ofHom (D.id_res j.unop.len)
  map_comp f g := congrArg AddCommGrpCat.ofHom (D.comp_res g.unop.toOrderHom f.unop.toOrderHom)

def bundledSetCocone {D : SimpAb.{u}} {P : AddCommGrpCat.{u}} {T : Type u} (c : SetCocone D P T) :
    Cocone (toMathlib D ⋙ coyoneda.obj (op P)) where
  pt := T
  ι := {
    app j := TypeCat.ofHom (fun h => c.leg j.unop.len h.hom)
    naturality := by
      intro i j a
      apply ConcreteCategory.hom_ext
      intro f
      exact c.nat a.unop.toOrderHom f.hom }

theorem preservesShapes_iff_lifts (P : AddCommGrpCat.{u}) :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) ↔ Projective.{u,u} P := by
  refine ⟨?_, preservesShapes P⟩
  intro hh
  apply (projective_iff_preserves).mpr
  intro D T c
  let F := toMathlib D
  let z := isColimitOfPreserves (coyoneda.obj (op P)) (abIsColimit F)
  let t := bundledSetCocone (P:=P) c
  let k := z.desc t
  refine ⟨(fun h => k (AddCommGrpCat.ofHom h)), ?_, ?_⟩
  · intro n f
    exact congrArg (fun g => TypeCat.Hom.hom g (AddCommGrpCat.ofHom f)) (z.fac t (op (.mk n)))
  · intro f hf
    have he := z.uniq t (TypeCat.ofHom (fun h => f h.hom)) (by
      intro j
      apply ConcreteCategory.hom_ext
      intro g
      exact hf j.unop.len g.hom)
    funext h
    exact congrArg (fun g => TypeCat.Hom.hom g (AddCommGrpCat.ofHom h)) he


/-- HTT Example 5.5.8.21 for ordinary abelian groups: projectivity is equivalent to
preservation of simplicial colimits by the actual Set-valued covariant Hom functor.
This does not assert the subsequent Spaces-valued or derived-category comparison. -/
theorem projective_iff_simplicialRealizations (P : AddCommGrpCat.{u}) :
    CategoryTheory.Projective P ↔ PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) := by
  rw [preservesShapes_iff_lifts]
  constructor
  · intro h B Q _ _ p hs f
    let _ : Epi (AddCommGrpCat.ofHom p) := (AddCommGrpCat.epi_iff_surjective _).2 hs
    obtain ⟨g,hg⟩ := CategoryTheory.Projective.factors (P:=P) (AddCommGrpCat.ofHom f) (AddCommGrpCat.ofHom p)
    exact ⟨g.hom, congrArg AddCommGrpCat.Hom.hom hg⟩
  · intro h
    constructor
    intro E X f p he
    obtain ⟨g,hg⟩ := h p.hom ((AddCommGrpCat.epi_iff_surjective p).1 he) f.hom
    exact ⟨AddCommGrpCat.ofHom g, AddCommGrpCat.hom_ext hg⟩


/-- The free cyclic abelian group is a positive test of the bundled realization theorem. -/
theorem int_preserves_simplicialRealizations :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ
      (coyoneda.obj (op (AddCommGrpCat.of ℤ))) := by
  apply (projective_iff_simplicialRealizations (AddCommGrpCat.of ℤ)).mp
  constructor
  intro E X f p he
  obtain ⟨b, hb⟩ := ((AddCommGrpCat.epi_iff_surjective p).1 he) (f.hom 1)
  let g : ℤ →+ E := AddMonoidHom.mk' (fun n ↦ n • b) (fun a c ↦ add_zsmul _ a c)
  refine ⟨AddCommGrpCat.ofHom g, AddCommGrpCat.hom_ext ?_⟩
  apply AddMonoidHom.ext
  intro n
  change p.hom (n • b) = f.hom n
  calc
    p.hom (n • b) = n • p.hom b := map_zsmul p.hom n b
    _ = n • f.hom 1 := by rw [hb]
    _ = f.hom (n • (1 : ℤ)) := (map_zsmul f.hom n 1).symm
    _ = f.hom n := by simp

/-- The cyclic group of order two fails the bundled preservation theorem:
the identity cannot lift through the original surjection from the integers. -/
theorem mod2_not_preserves_simplicialRealizations :
    ¬ PreservesColimitsOfShape SimplexCategoryᵒᵖ
      (coyoneda.obj (op (AddCommGrpCat.of (Fin 2)))) := by
  intro h
  let _ : CategoryTheory.Projective (AddCommGrpCat.of (Fin 2)) :=
    (projective_iff_simplicialRealizations (AddCommGrpCat.of (Fin 2))).mpr h
  let _ : Epi (AddCommGrpCat.ofHom HCF.HTT55821.mod2) :=
    (AddCommGrpCat.epi_iff_surjective _).2 HCF.HTT55821.mod2_surj
  obtain ⟨f, hf⟩ := CategoryTheory.Projective.factors (P := AddCommGrpCat.of (Fin 2))
    (AddCommGrpCat.ofHom (AddMonoidHom.id (Fin 2))) (AddCommGrpCat.ofHom HCF.HTT55821.mod2)
  have h1 := congrArg (fun k : Fin 2 →+ Fin 2 ↦ k 1)
    (congrArg AddCommGrpCat.Hom.hom hf)
  change HCF.HTT55821.mod2 (f.hom 1) = (1 : Fin 2) at h1
  rw [HCF.HTT55821.zero_int_hom f.hom] at h1
  exact (by decide : (0 : Fin 2) ≠ 1)
    (by simpa only [AddMonoidHom.zero_apply, map_zero] using h1)

end HCF.AbelianRealization
