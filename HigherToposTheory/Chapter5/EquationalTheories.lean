module

public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.Data.Set.Finite.Range

/-!
# Finitary equational theories and their finitely presented models

[HTT Example 5.3.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=398), April 9, 2017,
printed p. 380, mentions the structures given by algebraic operations subject to equational axioms.

An `EquationalTheory` consists of a set of sorts, of operation symbols, each with a finite list of
argument sorts and a value sort, and of a set of equations between terms of the same sort in
finitely many sorted variables. A model is a family of sets indexed by the sorts, with operations
which satisfy the equations. Groups and rings are the models of theories with one sort. Quivers, or
rings together with a module, need two sorts.

* `EquationalTheory.Model T`: the category of models; the morphisms are the families of maps which
  are compatible with the operations.
* `EquationalTheory.presented R`: the model with a family `X` of generators and a set `R` of
  relations, with its universal property `EquationalTheory.presentedHomEquiv`.
* `EquationalTheory.hasFilteredColimitsOfSize_model` and
  `EquationalTheory.preservesFilteredColimitsOfSize_underlying`: models have filtered colimits,
  which are computed on the underlying sets. This is where the finiteness of the arities enters.
* `EquationalTheory.isFinitelyPresentable_iff`: a model is a finitely presentable object if and only
  if it has a presentation with finitely many generators, in all sorts together, and finitely many
  relations.
* `EquationalTheory.exists_isColimit_finitelyPresented`: every model is a small filtered colimit of
  finitely presented ones.

For the last statement we index the finite presentations over `M` by a finite set `S` of elements
and a finite set of pairs of terms with the same value in `M`; these pairs may involve elements
outside `S`, and then they do not contribute.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace HigherToposTheory

/-- Sorts, and operation symbols with a finite list of argument sorts and a value sort. -/
structure AlgebraicSignature : Type (u + 1) where
  /-- The sorts. -/
  sorts : Type u
  /-- The operation symbols with given argument sorts and value sort. -/
  Operation : List sorts → sorts → Type u

namespace AlgebraicSignature

variable {S : AlgebraicSignature.{u}}

/-- Terms in a family `X` of sorted variables, indexed by their sort. -/
inductive Term (S : AlgebraicSignature.{u}) (X : S.sorts → Type u) : S.sorts → Type u
  | var {s : S.sorts} (x : X s) : Term S X s
  | app {l : List S.sorts} {s : S.sorts} (o : S.Operation l s)
      (a : ∀ i : Fin l.length, Term S X (l.get i)) : Term S X s

/-- One variable for each entry of a list of sorts. -/
inductive Variables (l : List S.sorts) : S.sorts → Type u
  | mk (i : Fin l.length) : Variables l (l.get i)

/-- An equation between two terms of the same sort. -/
abbrev Equation (S : AlgebraicSignature.{u}) (X : S.sorts → Type u) : Type u :=
  (s : S.sorts) × S.Term X s × S.Term X s

/-- An interpretation of the operation symbols on a family of sets. -/
class Structure (S : AlgebraicSignature.{u}) (M : S.sorts → Type u) where
  /-- The value of an operation. -/
  op {l : List S.sorts} {s : S.sorts} (o : S.Operation l s) (x : ∀ i : Fin l.length, M (l.get i)) :
    M s

/-- The terms form a structure. -/
instance (X : S.sorts → Type u) : S.Structure (S.Term X) := ⟨Term.app⟩

namespace Term

variable {X Y M N : S.sorts → Type u} [S.Structure M] [S.Structure N]

/-- The value of a term for given values of the variables. If the values are themselves terms, this
is substitution. -/
@[expose] def realize (v : ∀ s, X s → M s) : ∀ {s : S.sorts}, S.Term X s → M s
  | _, var x => v _ x
  | _, app o a => Structure.op o fun i ↦ (a i).realize v

/-- A change of variables. -/
@[expose] def relabel (f : ∀ s, X s → Y s) {s : S.sorts} (t : S.Term X s) : S.Term Y s :=
  t.realize fun s x ↦ var (f s x)

/-- Maps compatible with the operations are compatible with the values of terms. -/
theorem map_realize (h : ∀ s, M s → N s)
    (hh : ∀ {l s} (o : S.Operation l s) (x : ∀ i : Fin l.length, M (l.get i)),
      h s (Structure.op o x) = Structure.op o fun i ↦ h _ (x i))
    (v : ∀ s, X s → M s) {s : S.sorts} (t : S.Term X s) :
    h s (t.realize v) = t.realize fun s x ↦ h s (v s x) := by
  induction t with
  | var => rfl
  | app o a ih => exact (hh o _).trans (congrArg _ (funext ih))

/-- The value of a term after a substitution. -/
theorem realize_realize (σ : ∀ s, X s → S.Term Y s) (v : ∀ s, Y s → M s) {s : S.sorts}
    (t : S.Term X s) :
    (t.realize σ).realize v = t.realize fun s x ↦ (σ s x).realize v :=
  map_realize (fun _ ↦ realize v) (fun _ _ ↦ rfl) σ t

theorem realize_relabel (f : ∀ s, X s → Y s) (v : ∀ s, Y s → M s) {s : S.sorts}
    (t : S.Term X s) : (t.relabel f).realize v = t.realize fun s x ↦ v s (f s x) :=
  realize_realize _ v t

theorem relabel_relabel {Z : S.sorts → Type u} (f : ∀ s, X s → Y s) (g : ∀ s, Y s → Z s)
    {s : S.sorts} (t : S.Term X s) :
    (t.relabel f).relabel g = t.relabel fun s x ↦ g s (f s x) :=
  realize_relabel f _ t

theorem realize_var {s : S.sorts} (t : S.Term X s) : t.realize (fun _ ↦ var) = t := by
  induction t with
  | var => rfl
  | app o a ih => exact congrArg (app o) (funext ih)

theorem relabel_injective {f : ∀ s, X s → Y s} (hf : ∀ s, Function.Injective (f s)) {s : S.sorts} :
    Function.Injective (relabel f (s := s)) := by
  intro t
  induction t with
  | var x =>
      rintro (y | _) h
      · exact congrArg _ (hf _ (var.inj h))
      · cases h
  | app o a ih =>
      rintro (_ | ⟨o', b⟩) h
      · cases h
      · obtain ⟨rfl, h₁, h₂⟩ := app.inj h
        obtain rfl := eq_of_heq h₁
        exact congrArg _ (funext fun i ↦ ih i (congrFun (eq_of_heq h₂) i))

end Term

/-- The equation obtained by a change of variables. -/
@[expose] def Equation.relabel {X Y : S.sorts → Type u} (f : ∀ s, X s → Y s) (e : S.Equation X) :
    S.Equation Y :=
  ⟨e.1, e.2.1.relabel f, e.2.2.relabel f⟩

/-- An equation holds for given values of the variables. -/
@[expose] def Equation.Holds {X M : S.sorts → Type u} [S.Structure M] (e : S.Equation X)
    (v : ∀ s, X s → M s) : Prop :=
  e.2.1.realize v = e.2.2.realize v

theorem Equation.holds_relabel {X Y M : S.sorts → Type u} [S.Structure M] (f : ∀ s, X s → Y s)
    (e : S.Equation X) (v : ∀ s, Y s → M s) :
    (e.relabel f).Holds v ↔ e.Holds fun s x ↦ v s (f s x) := by
  unfold Holds relabel
  rw [Term.realize_relabel, Term.realize_relabel]

theorem Equation.relabel_injective {X Y : S.sorts → Type u} {f : ∀ s, X s → Y s}
    (hf : ∀ s, Function.Injective (f s)) : Function.Injective (Equation.relabel (S := S) f) := by
  rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (eq_of_heq h)
  exact congrArg (Sigma.mk s) (Prod.ext (Term.relabel_injective hf h₁)
    (Term.relabel_injective hf h₂))

end AlgebraicSignature

open AlgebraicSignature

/-- A finitary equational theory with a set of sorts: operation symbols with finitely many
arguments, and equations between terms in finitely many variables. -/
structure EquationalTheory : Type (u + 1) where
  /-- The sorts and the operation symbols. -/
  signature : AlgebraicSignature.{u}
  /-- The equations in variables of the sorts `l`. -/
  equations (l : List signature.sorts) : Set (signature.Equation (Variables l))

namespace EquationalTheory

/-- A model of an equational theory: a family of sets with operations which satisfy all the
equations. -/
structure Model (T : EquationalTheory.{u}) : Type (u + 1) where
  /-- The underlying sets. -/
  carrier : T.signature.sorts → Type u
  /-- The operations. -/
  [str : T.signature.Structure carrier]
  /-- The equations hold for all values of the variables. -/
  holds {l : List T.signature.sorts} {e : T.signature.Equation (Variables l)}
    (he : e ∈ T.equations l) (v : ∀ s, Variables l s → carrier s) : e.Holds v

variable {T : EquationalTheory.{u}}

namespace Model

instance : CoeFun T.Model (fun _ ↦ T.signature.sorts → Type u) := ⟨carrier⟩

attribute [instance] str

/-- A morphism of models is a family of maps which commutes with the operations. -/
@[ext]
structure Hom (M N : T.Model) where
  /-- The maps on the underlying sets. -/
  app (s : T.signature.sorts) : M s → N s
  /-- Compatibility with the operations. -/
  app_op {l : List T.signature.sorts} {s : T.signature.sorts} (o : T.signature.Operation l s)
    (x : ∀ i : Fin l.length, M (l.get i)) :
    app s (Structure.op o x) = Structure.op o fun i ↦ app _ (x i)

instance : Category.{u} T.Model where
  Hom := Hom
  id M := ⟨fun _ ↦ id, fun _ _ ↦ rfl⟩
  comp f g := ⟨fun s ↦ g.app s ∘ f.app s, fun o x ↦
    (congrArg (g.app _) (f.app_op o x)).trans (g.app_op o _)⟩

theorem hom_ext {M N : T.Model} {f g : M ⟶ N} (h : ∀ s x, f.app s x = g.app s x) : f = g :=
  Hom.ext (funext fun s ↦ funext (h s))

@[simp]
theorem id_app (M : T.Model) (s : T.signature.sorts) (x : M s) : Hom.app (𝟙 M) s x = x := rfl

@[simp]
theorem comp_app {M N P : T.Model} (f : M ⟶ N) (g : N ⟶ P) (s : T.signature.sorts) (x : M s) :
    (f ≫ g).app s x = g.app s (f.app s x) := rfl

theorem app_realize {M N : T.Model} (f : M ⟶ N) {X : T.signature.sorts → Type u}
    (v : ∀ s, X s → M s) {s : T.signature.sorts} (t : T.signature.Term X s) :
    f.app s (t.realize v) = t.realize fun s x ↦ f.app s (v s x) :=
  Term.map_realize f.app f.app_op v t

/-- Equations are preserved by morphisms. -/
theorem holds_app {M N : T.Model} (f : M ⟶ N) {X : T.signature.sorts → Type u}
    {v : ∀ s, X s → M s} {e : T.signature.Equation X} (h : e.Holds v) :
    e.Holds fun s x ↦ f.app s (v s x) :=
  (app_realize f v e.2.1).symm.trans ((congrArg _ h).trans (app_realize f v e.2.2))

/-- A morphism of models which is bijective on every sort is an isomorphism. -/
theorem isIso_of_bijective {M N : T.Model} (f : M ⟶ N) (hf : ∀ s, Function.Bijective (f.app s)) :
    IsIso f := by
  let e s := Equiv.ofBijective _ (hf s)
  have he (s) (y : N s) : f.app s ((e s).symm y) = y := (e s).apply_symm_apply y
  refine ⟨⟨fun s ↦ (e s).symm, fun {l s} o x ↦ (hf s).1 ?_⟩, ?_, ?_⟩
  · rw [f.app_op, he]
    exact congrArg _ (funext fun i ↦ (he _ (x i)).symm)
  · exact hom_ext fun s x ↦ (e s).symm_apply_apply x
  · exact hom_ext fun s y ↦ he s y

end Model

/-- The set of elements of a given sort. -/
@[expose] def underlying (T : EquationalTheory.{u}) (s : T.signature.sorts) : T.Model ⥤ Type u where
  obj M := M s
  map f := ↾f.app s

/-! ### Presentations -/

section Presentation

variable {X : T.signature.sorts → Type u} (R : Set (T.signature.Equation X))

/-- The congruence on terms generated by the relations `R` and by the equations of the theory. -/
inductive PresentedRel :
    ∀ {s : T.signature.sorts}, T.signature.Term X s → T.signature.Term X s → Prop
  | of {e : T.signature.Equation X} (he : e ∈ R) : PresentedRel e.2.1 e.2.2
  | equation {l : List T.signature.sorts} {e : T.signature.Equation (Variables l)}
      (he : e ∈ T.equations l) (v : ∀ s, Variables l s → T.signature.Term X s) :
      PresentedRel (e.2.1.realize v) (e.2.2.realize v)
  | app {l : List T.signature.sorts} {s : T.signature.sorts} (o : T.signature.Operation l s)
      {a b : ∀ i : Fin l.length, T.signature.Term X (l.get i)}
      (h : ∀ i, PresentedRel (a i) (b i)) : PresentedRel (Term.app o a) (Term.app o b)
  | refl {s} (t : T.signature.Term X s) : PresentedRel t t
  | symm {s} {t t' : T.signature.Term X s} (h : PresentedRel t t') : PresentedRel t' t
  | trans {s} {t t' t'' : T.signature.Term X s} (h : PresentedRel t t') (h' : PresentedRel t' t'') :
      PresentedRel t t''

/-- Terms up to the congruence generated by the relations and the equations. -/
@[expose, implicit_reducible] def presentedSetoid (s : T.signature.sorts) :
    Setoid (T.signature.Term X s) :=
  ⟨PresentedRel R, .refl, .symm, .trans⟩

/-- The underlying sets of the model with generators `X` and relations `R`. -/
abbrev PresentedCarrier (s : T.signature.sorts) : Type u := Quotient (presentedSetoid R s)

private abbrev termClass {s : T.signature.sorts} (t : T.signature.Term X s) :
    PresentedCarrier R s :=
  Quotient.mk _ t

private theorem termClass_out {s : T.signature.sorts} (m : PresentedCarrier R s) :
    termClass R m.out = m :=
  Quotient.out_eq m

noncomputable instance : T.signature.Structure (PresentedCarrier R) where
  op o x := Quotient.mk _ (Term.app o fun i ↦ (x i).out)

private theorem termClass_app {l : List T.signature.sorts} {s : T.signature.sorts}
    (o : T.signature.Operation l s) (a : ∀ i : Fin l.length, T.signature.Term X (l.get i)) :
    termClass R (Structure.op o a) = Structure.op o fun i ↦ termClass R (a i) :=
  Quotient.sound (PresentedRel.app o fun i ↦
    .symm (Quotient.exact (termClass_out R (termClass R (a i)))))

private theorem termClass_realize {Y : T.signature.sorts → Type u}
    (v : ∀ s, Y s → T.signature.Term X s) {s : T.signature.sorts} (t : T.signature.Term Y s) :
    termClass R (t.realize v) = t.realize fun s y ↦ termClass R (v s y) :=
  Term.map_realize (N := PresentedCarrier R) (fun _ ↦ termClass R) (termClass_app R) v t

/-- The model with generators `X` and relations `R`. -/
noncomputable def presented : T.Model where
  carrier := PresentedCarrier R
  holds {l e} he v := by
    have hv : v = fun s y ↦ termClass R (v s y).out :=
      funext fun s ↦ funext fun y ↦ (termClass_out R _).symm
    rw [hv]
    exact (termClass_realize R _ _).symm.trans
      ((Quotient.sound (PresentedRel.equation he _)).trans (termClass_realize R _ _))

/-- The element of the presented model given by a generator. -/
noncomputable def generator (s : T.signature.sorts) (x : X s) : presented R s :=
  Quotient.mk (presentedSetoid R s) (Term.var x)

private theorem realize_generator {s : T.signature.sorts} (t : T.signature.Term X s) :
    t.realize (generator R) = (termClass R t : presented R s) := by
  refine (termClass_realize R (fun _ ↦ Term.var) t).symm.trans ?_
  rw [Term.realize_var]

/-- Every element of a presented model is the value of a term in the generators. -/
theorem exists_realize_generator {s : T.signature.sorts} (m : presented R s) :
    ∃ t : T.signature.Term X s, t.realize (generator R) = m := by
  obtain ⟨t, rfl⟩ := Quotient.exists_rep m
  exact ⟨t, realize_generator R t⟩

/-- The relations hold in the presented model. -/
theorem holds_generator {e : T.signature.Equation X} (he : e ∈ R) : e.Holds (generator R) := by
  unfold Equation.Holds
  rw [realize_generator, realize_generator]
  exact Quotient.sound (.of he)

private theorem realize_eq_of_rel {M : T.Model} (f : ∀ s, X s → M s) (hf : ∀ e ∈ R, e.Holds f)
    {s : T.signature.sorts} {t t' : T.signature.Term X s} (h : PresentedRel R t t') :
    t.realize f = t'.realize f := by
  induction h with
  | of he => exact hf _ he
  | equation he v =>
      rw [Term.realize_realize, Term.realize_realize]
      exact M.holds he _
  | app o _ ih => exact congrArg (Structure.op o) (funext ih)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

variable {R}

/-- A choice of elements of `M` which satisfies the relations defines a morphism. -/
noncomputable def presentedDesc {M : T.Model} (f : ∀ s, X s → M s) (hf : ∀ e ∈ R, e.Holds f) :
    presented R ⟶ M where
  app s := Quotient.lift (Term.realize f) fun _ _ h ↦ realize_eq_of_rel R f hf h
  app_op {l s} o x := by
    have hx : x = fun i ↦ termClass R (x i).out := funext fun i ↦ (termClass_out R _).symm
    rw [hx]
    exact congrArg (Quotient.lift _ _) (termClass_app R o _).symm

@[simp]
theorem presentedDesc_generator {M : T.Model} (f : ∀ s, X s → M s) (hf : ∀ e ∈ R, e.Holds f)
    (s : T.signature.sorts) (x : X s) :
    (presentedDesc f hf).app s (generator R s x) = f s x := by
  rfl

/-- Morphisms from a presented model are determined by their values on the generators. -/
theorem presented_hom_ext {M : T.Model} {f g : presented R ⟶ M}
    (h : ∀ s x, f.app s (generator R s x) = g.app s (generator R s x)) : f = g := by
  refine Model.hom_ext fun s m ↦ ?_
  obtain ⟨t, rfl⟩ := exists_realize_generator R m
  rw [Model.app_realize, Model.app_realize, funext fun s ↦ funext (h s)]

/-- The universal property of the model with generators `X` and relations `R`. -/
noncomputable def presentedHomEquiv (M : T.Model) :
    (presented R ⟶ M) ≃ {f : ∀ s, X s → M s // ∀ e ∈ R, e.Holds f} where
  toFun φ := ⟨fun s x ↦ φ.app s (generator R s x), fun _ he ↦
    Model.holds_app φ (holds_generator R he)⟩
  invFun f := presentedDesc f.1 f.2
  left_inv _ := presented_hom_ext fun _ _ ↦ rfl
  right_inv _ := rfl

end Presentation

/-- A model is finitely presented if it is isomorphic to a model given by finitely many generators,
in all sorts together, and finitely many relations. -/
@[expose] def IsFinitelyPresented (M : T.Model) : Prop :=
  ∃ (X : T.signature.sorts → Type u) (_ : Finite ((s : T.signature.sorts) × X s))
    (R : Set (T.signature.Equation X)), R.Finite ∧ Nonempty (presented R ≅ M)

theorem isFinitelyPresented_presented {X : T.signature.sorts → Type u}
    [Finite ((s : T.signature.sorts) × X s)] {R : Set (T.signature.Equation X)} (hR : R.Finite) :
    IsFinitelyPresented (presented R) :=
  ⟨X, inferInstance, R, hR, ⟨Iso.refl _⟩⟩

theorem IsFinitelyPresented.of_iso {M N : T.Model} (h : IsFinitelyPresented M) (e : M ≅ N) :
    IsFinitelyPresented N := by
  obtain ⟨X, _, R, hR, ⟨e'⟩⟩ := h
  exact ⟨X, inferInstance, R, hR, ⟨e' ≪≫ e⟩⟩

/-- The generators of a presentation may be renamed along bijections. -/
theorem nonempty_presented_iso_of_equiv {X Y : T.signature.sorts → Type u} (e : ∀ s, X s ≃ Y s)
    (R : Set (T.signature.Equation X)) :
    Nonempty (presented (Equation.relabel (fun s ↦ e s) '' R) ≅ presented R) := by
  refine ⟨⟨presentedDesc (fun s y ↦ generator R s ((e s).symm y)) ?_,
    presentedDesc (fun s x ↦ generator _ s (e s x)) ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [Equation.holds_relabel]
    simpa only [Equiv.symm_apply_apply] using holds_generator R hp
  · exact fun p hp ↦ (Equation.holds_relabel _ _ _).1
      (holds_generator _ (Set.mem_image_of_mem _ hp))
  · exact presented_hom_ext fun s y ↦ by simp
  · exact presented_hom_ext fun s x ↦ by simp

/-- Up to isomorphism there is only a set of finitely presented models. -/
instance : ObjectProperty.EssentiallySmall.{u} (IsFinitelyPresented (T := T)) where
  exists_small_le' := by
    let G (d : (n : ℕ) × (Fin n → T.signature.sorts)) (s : T.signature.sorts) : Type u :=
      ULift.{u} {i : Fin d.1 // d.2 i = s}
    let f (d : (d : (n : ℕ) × (Fin n → T.signature.sorts)) × Set (T.signature.Equation (G d))) :
      T.Model := presented d.2
    refine ⟨.ofObj f, inferInstance, ?_⟩
    rintro M ⟨X, _, R, _, ⟨e⟩⟩
    obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin ((s : T.signature.sorts) × X s)
    let d : (n : ℕ) × (Fin n → T.signature.sorts) := ⟨n, fun i ↦ (a.symm i).1⟩
    let b (s : T.signature.sorts) : X s ≃ G d s :=
      ((Equiv.sigmaSubtype s).symm.trans (a.symm.subtypeEquiv fun _ ↦ Iff.rfl).symm).trans
        Equiv.ulift.symm
    obtain ⟨c⟩ := nonempty_presented_iso_of_equiv b R
    exact ⟨_, ObjectProperty.ofObj_apply f ⟨d, _⟩, ⟨e.symm ≪≫ c.symm⟩⟩

/-! ### Filtered colimits of models -/

section Stages

variable {J : Type u} [SmallCategory J] [IsFiltered J] {A : Type*} [Finite A]
  {G : A → J ⥤ Type u} {c : ∀ a, Cocone (G a)}

/-- Finitely many elements of filtered colimits come from a common stage. -/
private theorem exists_common_lift (hc : ∀ a, IsColimit (c a)) (x : ∀ a, (c a).pt) :
    ∃ (j : J) (y : ∀ a, (G a).obj j), ∀ a, (c a).ι.app j (y a) = x a := by
  classical
  let _ := Fintype.ofFinite A
  choose j y hy using fun a ↦ Types.jointly_surjective_of_isColimit (hc a) (x a)
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f (a : A) : j a ⟶ k := (hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).some
  exact ⟨k, fun a ↦ (G a).map (f a) (y a), fun a ↦
    (ConcreteCategory.congr_hom ((c a).w (f a)) (y a)).trans (hy a)⟩

/-- Finitely many equalities in filtered colimits hold at a common later stage. -/
private theorem exists_common_eq (hc : ∀ a, IsColimit (c a)) {j : J} (x y : ∀ a, (G a).obj j)
    (h : ∀ a, (c a).ι.app j (x a) = (c a).ι.app j (y a)) :
    ∃ (k : J) (f : j ⟶ k), ∀ a, (G a).map f (x a) = (G a).map f (y a) := by
  choose l g hg using fun a ↦ (Types.FilteredColimit.isColimit_eq_iff' (hc a) _ _).1 (h a)
  obtain ⟨k, f, g', hf⟩ := IsFiltered.wideSpan g
  refine ⟨k, f, fun a ↦ ?_⟩
  rw [← hf a, Functor.map_comp]
  exact congrArg ((G a).map (g' a)) (hg a)

end Stages

section FilteredColimits

variable {J : Type u} [SmallCategory J] {F : J ⥤ T.Model}
  {t : ∀ s, Cocone (F ⋙ underlying T s)}

private theorem cocone_w (t : ∀ s, Cocone (F ⋙ underlying T s)) {j k : J} (f : j ⟶ k)
    {s : T.signature.sorts} (x : F.obj j s) :
    (t s).ι.app k ((F.map f).app s x) = (t s).ι.app j x :=
  ConcreteCategory.congr_hom ((t s).w f) x

variable [IsFiltered J]

private noncomputable def colimitOperation (ht : ∀ s, IsColimit (t s))
    {l : List T.signature.sorts} {s : T.signature.sorts} (o : T.signature.Operation l s)
    (x : ∀ i : Fin l.length, (t (l.get i)).pt) : (t s).pt :=
  let h := exists_common_lift (fun i : Fin l.length ↦ ht (l.get i)) x
  (t s).ι.app h.choose (Structure.op o h.choose_spec.choose : F.obj h.choose s)

private theorem colimitOperation_eq (ht : ∀ s, IsColimit (t s))
    {l : List T.signature.sorts} {s : T.signature.sorts} (o : T.signature.Operation l s) {j : J}
    (y : ∀ i : Fin l.length, F.obj j (l.get i)) :
    colimitOperation ht o (fun i ↦ (t _).ι.app j (y i)) =
      (t s).ι.app j (Structure.op o y : F.obj j s) := by
  let h := exists_common_lift (fun i : Fin l.length ↦ ht (l.get i))
    fun i ↦ (t _).ι.app j (y i)
  let j' := h.choose
  let z : ∀ i : Fin l.length, F.obj j' (l.get i) := h.choose_spec.choose
  have hz (i) : (t _).ι.app j' (z i) = (t _).ι.app j (y i) := h.choose_spec.choose_spec i
  let a := IsFiltered.leftToMax j' j
  let b := IsFiltered.rightToMax j' j
  obtain ⟨k, f, hf⟩ := exists_common_eq (fun i : Fin l.length ↦ ht (l.get i))
    (fun i ↦ (F.map a).app _ (z i)) (fun i ↦ (F.map b).app _ (y i)) fun i ↦
      (cocone_w t a (z i)).trans ((hz i).trans (cocone_w t b (y i)).symm)
  have hf' : (fun i ↦ (F.map f).app _ ((F.map a).app _ (z i))) =
      fun i ↦ (F.map f).app _ ((F.map b).app _ (y i)) := funext hf
  change (t s).ι.app j' (Structure.op o z : F.obj j' s) = _
  rw [← cocone_w t a, ← cocone_w t b, ← cocone_w t f, ← cocone_w t f ((F.map b).app _ _),
    (F.map a).app_op, (F.map f).app_op, (F.map b).app_op, (F.map f).app_op, hf']

/-- The colimits of the underlying sets with the operations induced by the stages. -/
private noncomputable abbrev colimitStructure (ht : ∀ s, IsColimit (t s)) :
    T.signature.Structure fun s ↦ (t s).pt :=
  ⟨colimitOperation ht⟩

private noncomputable def filteredColimitModel (ht : ∀ s, IsColimit (t s)) : T.Model where
  carrier s := (t s).pt
  str := colimitStructure ht
  holds {l e} he v := by
    let := colimitStructure ht
    obtain ⟨j, y, hy⟩ := exists_common_lift (fun i : Fin l.length ↦ ht (l.get i))
      fun i ↦ v _ (.mk i)
    let y' : ∀ s, Variables l s → F.obj j s := fun _ x ↦ match x with | .mk i => y i
    have hv : v = fun s x ↦ (t s).ι.app j (y' s x) := by
      funext s x
      obtain ⟨i⟩ := x
      exact (hy i).symm
    have h {s} (p : T.signature.Term (Variables l) s) :
        (t s).ι.app j (p.realize y') = p.realize v := by
      rw [hv]
      exact Term.map_realize (M := F.obj j) (N := fun s ↦ (t s).pt) (fun s ↦ (t s).ι.app j)
        (fun o x ↦ (colimitOperation_eq ht o x).symm) y' p
    exact (h _).symm.trans ((congrArg _ ((F.obj j).holds he y')).trans (h _))

private noncomputable def filteredColimitCocone (ht : ∀ s, IsColimit (t s)) : Cocone F where
  pt := filteredColimitModel ht
  ι :=
    { app j := ⟨fun s ↦ (t s).ι.app j, fun o y ↦ (colimitOperation_eq ht o y).symm⟩
      naturality _ _ f := Model.hom_ext fun _ x ↦ cocone_w t f x }

private noncomputable def filteredColimitDesc (ht : ∀ s, IsColimit (t s)) (c : Cocone F) :
    filteredColimitModel ht ⟶ c.pt where
  app s := (ht s).desc ((underlying T s).mapCocone c)
  app_op {l s} o x := by
    obtain ⟨j, y, hy⟩ := exists_common_lift (fun i : Fin l.length ↦ ht (l.get i)) x
    obtain rfl : (fun i ↦ (t _).ι.app j (y i)) = x := funext hy
    have h {s} (z : F.obj j s) : (ht s).desc ((underlying T s).mapCocone c) ((t s).ι.app j z) =
        (c.ι.app j).app s z :=
      ConcreteCategory.congr_hom ((ht s).fac ((underlying T s).mapCocone c) j) z
    refine (congrArg _ (colimitOperation_eq ht o y)).trans ((h _).trans ?_)
    exact ((c.ι.app j).app_op o y).trans (congrArg _ (funext fun i ↦ (h (y i)).symm))

private noncomputable def filteredColimitIsColimit (ht : ∀ s, IsColimit (t s)) :
    IsColimit (filteredColimitCocone ht) where
  desc := filteredColimitDesc ht
  fac c j := Model.hom_ext fun s x ↦
    ConcreteCategory.congr_hom ((ht s).fac ((underlying T s).mapCocone c) j) x
  uniq c m h := Model.hom_ext fun s x ↦ ConcreteCategory.congr_hom
    ((ht s).uniq ((underlying T s).mapCocone c) ((underlying T s).map m) fun j ↦
      congrArg (underlying T s).map (h j)) x

end FilteredColimits

/-- The category of models has small filtered colimits. -/
instance hasFilteredColimitsOfSize_model : HasFilteredColimitsOfSize.{u, u} T.Model where
  HasColimitsOfShape _ _ _ :=
    ⟨fun F ↦ ⟨_, filteredColimitIsColimit fun s ↦ colimit.isColimit (F ⋙ underlying T s)⟩⟩

/-- Filtered colimits of models are computed on the underlying sets. -/
instance preservesFilteredColimitsOfSize_underlying (s : T.signature.sorts) :
    PreservesFilteredColimitsOfSize.{u, u} (underlying T s) where
  preserves_filtered_colimits _ _ _ := ⟨fun {F} ↦
    preservesColimit_of_preserves_colimit_cocone
      (filteredColimitIsColimit fun s ↦ colimit.isColimit (F ⋙ underlying T s))
      (colimit.isColimit (F ⋙ underlying T s))⟩

/-- A cocone of models over a filtered diagram is a colimit if it is one on the underlying sets. -/
theorem nonempty_isColimit_of_underlying {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ T.Model} {c : Cocone F}
    (hc : ∀ s, Nonempty (IsColimit ((underlying T s).mapCocone c))) : Nonempty (IsColimit c) := by
  have : HasColimitsOfShape J T.Model := HasFilteredColimitsOfSize.HasColimitsOfShape J
  let d := colimit.desc F c
  have : IsIso d := Model.isIso_of_bijective d fun s ↦ by
    obtain ⟨h⟩ := hc s
    let h' := isColimitOfPreserves (underlying T s) (colimit.isColimit F)
    have hd : (underlying T s).map d = (h'.coconePointUniqueUpToIso h).hom :=
      h'.hom_ext fun j ↦ ((underlying T s).map_comp _ _).symm.trans
        ((congrArg (underlying T s).map (colimit.ι_desc c j)).trans
          (h'.comp_coconePointUniqueUpToIso_hom h j).symm)
    exact (isIso_iff_bijective ((underlying T s).map d)).1 (hd ▸ inferInstance)
  have : IsIso ((colimit.isColimit F).desc c) := this
  exact ⟨IsColimit.ofPointIso (colimit.isColimit F)⟩

/-! ### Compactness of finite presentations -/

section Compact

variable {X : T.signature.sorts → Type u} [Finite ((s : T.signature.sorts) × X s)]
  {R : Set (T.signature.Equation X)}

/-- A model with finitely many generators and relations is a finitely presentable object. -/
theorem isFinitelyPresentable_presented (hR : R.Finite) :
    IsFinitelyPresentable.{u} (presented R) := by
  refine isFinitelyPresentable_iff_preservesFilteredColimits.2
    ⟨fun J _ _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let ht (s) : IsColimit ((underlying T s).mapCocone c) := isColimitOfPreserves _ hc
  have : Finite R := hR
  refine Types.FilteredColimit.isColimitOf' _ _ (fun φ ↦ ?_) fun j φ ψ h ↦ ?_
  · change presented R ⟶ c.pt at φ
    obtain ⟨j, y, hy⟩ := exists_common_lift (fun x : (s : T.signature.sorts) × X s ↦ ht x.1)
      fun x ↦ φ.app _ (generator R _ x.2)
    let y' : ∀ s, X s → F.obj j s := fun s x ↦ y ⟨s, x⟩
    have hy' : (fun s x ↦ (c.ι.app j).app s (y' s x)) = fun s x ↦ φ.app s (generator R s x) :=
      funext fun s ↦ funext fun x ↦ hy ⟨s, x⟩
    obtain ⟨k, f, hf⟩ := exists_common_eq (fun e : R ↦ ht e.1.1) (j := j)
      (fun e ↦ e.1.2.1.realize y') (fun e ↦ e.1.2.2.realize y') fun e ↦ by
        change (c.ι.app j).app _ _ = (c.ι.app j).app _ _
        rw [Model.app_realize, Model.app_realize, hy']
        exact Model.holds_app φ (holds_generator R e.2)
    refine ⟨k, presentedDesc (fun s x ↦ (F.map f).app s (y' s x)) fun e he ↦ ?_, ?_⟩
    · exact (Model.app_realize _ _ _).symm.trans ((hf ⟨e, he⟩).trans (Model.app_realize _ _ _))
    · refine presented_hom_ext fun s x ↦ (hy ⟨s, x⟩).symm.trans ?_
      exact (cocone_w (fun s ↦ (underlying T s).mapCocone c) f (y' s x)).symm
  · change presented R ⟶ F.obj j at φ ψ
    obtain ⟨k, f, hf⟩ := exists_common_eq
      (fun x : (s : T.signature.sorts) × X s ↦ ht x.1)
      (fun x ↦ φ.app _ (generator R _ x.2)) (fun x ↦ ψ.app _ (generator R _ x.2)) fun x ↦
        congrArg (fun g : presented R ⟶ c.pt ↦ g.app _ (generator R _ x.2)) h
    exact ⟨k, f, presented_hom_ext fun s x ↦ hf ⟨s, x⟩⟩

/-- A retract of a model with finitely many generators and relations is finitely presented: add the
relations saying that the idempotent fixes the generators. -/
private theorem isFinitelyPresented_of_retract (hR : R.Finite) {M : T.Model}
    (i : M ⟶ presented R) (r : presented R ⟶ M) (h : i ≫ r = 𝟙 M) : IsFinitelyPresented M := by
  have hr {s} (m : M s) : r.app s (i.app s m) = m :=
    congrArg (fun g : M ⟶ M ↦ g.app s m) h
  choose p hp using fun x : (s : T.signature.sorts) × X s ↦
    exists_realize_generator R (i.app _ (r.app _ (generator R _ x.2)))
  let R' := R ∪ Set.range fun x : (s : T.signature.sorts) × X s ↦
    (⟨x.1, Term.var x.2, p x⟩ : T.signature.Equation X)
  have hR' : R'.Finite := hR.union (Set.finite_range _)
  let q : presented R ⟶ presented R' :=
    presentedDesc (generator R') fun e he ↦ holds_generator R' (.inl he)
  let r' : presented R' ⟶ M := presentedDesc (fun s x ↦ r.app s (generator R s x)) (by
    rintro e (he | ⟨x, rfl⟩)
    · exact Model.holds_app r (holds_generator R he)
    · change r.app _ (generator R _ x.2) = (p x).realize _
      rw [← Model.app_realize, hp, hr])
  have hq : q ≫ r' = r := presented_hom_ext fun _ _ ↦ rfl
  refine (isFinitelyPresented_presented hR').of_iso ⟨r', i ≫ q, ?_, ?_⟩
  · refine presented_hom_ext fun s x ↦ ?_
    change q.app s (i.app s (r.app s (generator R s x))) = generator R' s x
    rw [← hp ⟨s, x⟩, Model.app_realize]
    exact (holds_generator R' (.inr ⟨⟨s, x⟩, rfl⟩)).symm
  · rw [Category.assoc, hq, h]

end Compact

/-! ### Every model is a filtered colimit of finitely presented ones -/

section Exhaustion

variable (M : T.Model)

/-- The equations between terms in the elements of `M` which hold in `M`. -/
private abbrev TrueEquation : Type u :=
  {e : T.signature.Equation M // e.Holds (M := M) fun _ ↦ id}

/-- Finite sets of elements and of true equations. -/
private structure FiniteStage : Type u where
  elements : Finset ((s : T.signature.sorts) × M s)
  equations : Finset (TrueEquation M)

private instance : PartialOrder (FiniteStage M) :=
  PartialOrder.lift (fun I ↦ (I.elements, I.equations)) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

private instance : IsFiltered (FiniteStage M) := by
  classical
  have : Nonempty (FiniteStage M) := ⟨⟨∅, ∅⟩⟩
  have : IsDirectedOrder (FiniteStage M) := ⟨fun I I' ↦
    ⟨⟨I.elements ∪ I'.elements, I.equations ∪ I'.equations⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩⟩
  infer_instance

variable {M}

/-- The chosen elements of a given sort. -/
private abbrev stageGenerators (I : FiniteStage M) (s : T.signature.sorts) : Type u :=
  {m : M s // (⟨s, m⟩ : (s : T.signature.sorts) × M s) ∈ I.elements}

private instance (I : FiniteStage M) : Finite ((s : T.signature.sorts) × stageGenerators I s) :=
  Finite.of_injective (β := I.elements) (fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩) (by
    rintro ⟨s, m, hm⟩ ⟨s', m', hm'⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (congrArg Subtype.val h)
    obtain rfl := eq_of_heq h
    rfl)

/-- The chosen equations which only involve the chosen elements. -/
private def stageRelations (I : FiniteStage M) : Set (T.signature.Equation (stageGenerators I)) :=
  Equation.relabel (fun _ ↦ Subtype.val) ⁻¹' (Subtype.val '' (I.equations : Set (TrueEquation M)))

private theorem finite_stageRelations (I : FiniteStage M) : (stageRelations I).Finite :=
  (I.equations.finite_toSet.image _).preimage
    (Equation.relabel_injective fun _ ↦ Subtype.val_injective).injOn

private noncomputable def stageMap {I I' : FiniteStage M} (h : I ≤ I') :
    presented (stageRelations I) ⟶ presented (stageRelations I') :=
  presentedDesc (fun s x ↦ generator (stageRelations I') s ⟨x.1, h.1 x.2⟩) (by
    rintro e ⟨q, hq, hqe⟩
    let f (s) (x : stageGenerators I s) : stageGenerators I' s := ⟨x.1, h.1 x.2⟩
    refine (Equation.holds_relabel f e _).1 (holds_generator (stageRelations I') ⟨q, h.2 hq, ?_⟩)
    rw [hqe]
    simp only [Equation.relabel, Term.relabel_relabel, f])

private noncomputable def stageDiagram (M : T.Model) : FiniteStage M ⥤ T.Model where
  obj I := presented (stageRelations I)
  map h := stageMap (leOfHom h)
  map_id _ := presented_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := presented_hom_ext fun _ _ ↦ rfl

private noncomputable def stageDesc (I : FiniteStage M) : presented (stageRelations I) ⟶ M :=
  presentedDesc (fun _ ↦ Subtype.val) (by
    rintro e ⟨q, _, hqe⟩
    have hq := q.2
    rw [hqe] at hq
    exact (Equation.holds_relabel (fun _ ↦ Subtype.val) e _).1 hq)

private noncomputable def stageCocone (M : T.Model) :
    stageDiagram M ⟶ (Functor.const (FiniteStage M)).obj M where
  app I := stageDesc I
  naturality _ _ _ := presented_hom_ext fun _ _ ↦ rfl

private theorem nonempty_isColimit_stageCocone (M : T.Model) :
    Nonempty (IsColimit (Cocone.mk M (stageCocone M))) := by
  classical
  refine nonempty_isColimit_of_underlying fun s ↦ ⟨Types.FilteredColimit.isColimitOf' _ _
    (fun m ↦ ?_) fun I a b h ↦ ?_⟩
  · change M s at m
    let I : FiniteStage M := ⟨{⟨s, m⟩}, ∅⟩
    exact ⟨I, generator (stageRelations I) s ⟨m, Finset.mem_singleton_self _⟩, rfl⟩
  · change presented (stageRelations I) s at a b
    obtain ⟨p, rfl⟩ := exists_realize_generator _ a
    obtain ⟨p', rfl⟩ := exists_realize_generator _ b
    change (stageDesc I).app s _ = (stageDesc I).app s _ at h
    rw [Model.app_realize, Model.app_realize] at h
    let e : T.signature.Equation (stageGenerators I) := ⟨s, p, p'⟩
    let q : TrueEquation M := ⟨e.relabel fun _ ↦ Subtype.val,
      (Equation.holds_relabel _ e _).2 h⟩
    let I' : FiniteStage M := ⟨I.elements, insert q I.equations⟩
    have hI : I ≤ I' := ⟨le_rfl, Finset.subset_insert _ _⟩
    refine ⟨I', homOfLE hI, ?_⟩
    change (stageMap hI).app s _ = (stageMap hI).app s _
    rw [Model.app_realize, Model.app_realize]
    exact holds_generator (stageRelations I') (e := e) ⟨q, Finset.mem_insert_self _ _, rfl⟩

/-- Every model is a small filtered colimit of finitely presented models. -/
theorem exists_isColimit_finitelyPresented (M : T.Model) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ T.Model)
      (α : F ⟶ (Functor.const J).obj M),
      (∀ j, IsFinitelyPresented (F.obj j)) ∧ Nonempty (IsColimit (Cocone.mk M α)) :=
  ⟨FiniteStage M, inferInstance, inferInstance, stageDiagram M, stageCocone M,
    fun I ↦ isFinitelyPresented_presented (finite_stageRelations I),
    nonempty_isColimit_stageCocone M⟩

end Exhaustion

/-- The finitely presentable objects of the category of models are the models which have a
presentation by finitely many generators and relations. -/
theorem isFinitelyPresentable_iff (M : T.Model) :
    IsFinitelyPresentable.{u} M ↔ IsFinitelyPresented M := by
  have : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  constructor
  · intro _
    obtain ⟨J, _, _, F, α, hF, ⟨hα⟩⟩ := exists_isColimit_finitelyPresented M
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hα (𝟙 M)
    obtain ⟨X, _, R, hR, ⟨e⟩⟩ := hF j
    exact isFinitelyPresented_of_retract hR (p ≫ e.inv) (e.hom ≫ α.app j) (by simpa using hp)
  · rintro ⟨X, _, R, hR, ⟨e⟩⟩
    have := isFinitelyPresentable_presented hR
    exact isCardinalPresentable_of_iso e Cardinal.aleph0.{u}

end EquationalTheory

end HigherToposTheory
