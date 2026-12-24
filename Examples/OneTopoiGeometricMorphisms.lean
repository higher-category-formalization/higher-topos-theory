module

import HigherToposTheory.Chapter6.OneTopoiGeometricMorphisms
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.SingleObj

/-!
# Example for HTT Remark 6.4.5.2: the points of the topos of `G`-sets

Let `G` be a group. The geometric morphisms from the topos of sets to the topos of `G`-sets form a
category which is equivalent to `G`, regarded as a category with one object (`pointsEquivalence`).
So the ∞-category `Fun_*(Set, G-Set)` is equivalent to the classifying space of `G`
(`exists_points_groupSets_equivalence`). In particular it is not discrete if `G` is nontrivial.

Let `P : G-Set ⥤ Set` be the inverse image functor of a point, and let `t ∈ P(G)`. An element `x`
of a `G`-set `F` has an orbit map `G ⟶ F`, and `P` of the orbit map sends `t` to an element of
`P(F)`. This gives a natural map from the underlying set of `F` to `P(F)`. It is surjective because
`P` preserves products and colimits, and injective because `P` preserves equalizers and the empty
colimit.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet

universe u

namespace HigherToposTheoryExamples.OneTopoiGeometricMorphisms

noncomputable section

variable (G : Type u) [Group G]

/-- The category of `G`-sets. -/
abbrev GroupSets := SingleObj G ⥤ Type u

/-- The underlying set of a `G`-set. -/
abbrev underlying : GroupSets G ⥤ Type u := (evaluation _ _).obj (SingleObj.star G)

/-- `G` with left translations. -/
abbrev regular : GroupSets G := coyoneda.obj (op (SingleObj.star G))

variable {G}

/-- The orbit map `h ↦ h x` of an element of a `G`-set. -/
def orbitMap {F : GroupSets G} (x : (underlying G).obj F) : regular G ⟶ F :=
  coyonedaEquiv.symm x

theorem orbitMap_comp {F F' : GroupSets G} (x : (underlying G).obj F) (φ : F ⟶ F') :
    orbitMap x ≫ φ = orbitMap (φ.app (SingleObj.star G) x) := by
  ext a h
  exact NatTrans.naturality_apply φ (X := SingleObj.star G) (Y := SingleObj.star G) h x

theorem orbitMap_injective {F : GroupSets G} :
    Function.Injective (orbitMap : (underlying G).obj F → (regular G ⟶ F)) :=
  (coyonedaEquiv (X := SingleObj.star G) (F := F)).symm.injective

section Point

variable {P : GroupSets G ⥤ Type u} {R : Type u ⥤ GroupSets G}

/-- The orbit maps of `Z` are jointly surjective after a functor `P` with a right adjoint. -/
theorem exists_orbitMap (adj : P ⊣ R) {Z : GroupSets G} (s : P.obj Z) :
    ∃ (z : (underlying G).obj Z) (t : P.obj (regular G)), P.map (orbitMap z) t = s := by
  let Q (s : P.obj Z) : Prop :=
    ∃ (z : (underlying G).obj Z) (t : P.obj (regular G)), P.map (orbitMap z) t = s
  let χ : P.obj Z ⟶ ULift.{u} Prop := ↾fun s ↦ ULift.up (Q s)
  let χ' : P.obj Z ⟶ ULift.{u} Prop := ↾fun _ ↦ ULift.up True
  have h : χ = χ' := by
    have key (z : (underlying G).obj Z) : P.map (orbitMap z) ≫ χ = P.map (orbitMap z) ≫ χ' := by
      ext t
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z, t, rfl⟩⟩
    apply (adj.homEquiv _ _).injective
    ext a z
    refine orbitMap_injective ?_
    have hz := congrArg (adj.homEquiv _ _) (key z)
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left, orbitMap_comp,
      orbitMap_comp] at hz
    exact hz
  exact cast (congrArg (fun k ↦ (k s).down) h).symm trivial

variable [PreservesFiniteLimits P]

/-- `P(G)` is nonempty. -/
theorem nonempty_regular (adj : P ⊣ R) : Nonempty (P.obj (regular G)) := by
  have h : IsTerminal (P.obj (⊤_ _)) := terminalIsTerminal.isTerminalObj P _
  obtain ⟨-, t, -⟩ := exists_orbitMap adj (h.from PUnit PUnit.unit)
  exact ⟨t⟩

/-- An element `t` of `P(G)` defines the natural map `x ↦ P(h ↦ h x)(t)`. -/
def pointMap (P : GroupSets G ⥤ Type u) (t : P.obj (regular G)) : underlying G ⟶ P where
  app F := ↾fun x ↦ P.map (orbitMap x) t
  naturality F F' φ := by
    ext x
    change P.map (orbitMap (φ.app (SingleObj.star G) x)) t = P.map φ (P.map (orbitMap x) t)
    rw [← orbitMap_comp, Functor.map_comp_apply]

/-- The functor `P` is isomorphic to the underlying set functor. -/
theorem bijective_pointMap (adj : P ⊣ R) (t : P.obj (regular G)) (F : GroupSets G) :
    Function.Bijective ((pointMap P t).app F) := by
  constructor
  · intro x x' h
    have hE := isLimitForkMapOfIsLimit P _ (equalizerIsEqualizer (orbitMap x) (orbitMap x'))
    obtain ⟨l, hl⟩ := Fork.IsLimit.lift' hE (↾fun _ : PUnit ↦ t) (by ext; exact h)
    obtain ⟨z, -⟩ := exists_orbitMap adj (l PUnit.unit)
    let g : G := (equalizer.ι (orbitMap x) (orbitMap x')).app (SingleObj.star G) z
    have hg : F.map (X := SingleObj.star G) (Y := SingleObj.star G) g x =
        F.map (X := SingleObj.star G) (Y := SingleObj.star G) g x' :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (equalizer.condition (orbitMap x) (orbitMap x')) (SingleObj.star G)) z
    exact (ConcreteCategory.bijective_of_isIso (F.map (X := SingleObj.star G)
      (Y := SingleObj.star G) g)).1 hg
  · intro s
    have hB := mapIsLimitOfPreservesOfIsLimit P _ _ (prodIsProd (regular G) F)
    obtain ⟨l, hl₁, hl₂⟩ := BinaryFan.IsLimit.lift' hB (↾fun _ : PUnit ↦ t) (↾fun _ ↦ s)
    obtain ⟨z, t', ht'⟩ := exists_orbitMap adj (l PUnit.unit)
    let h : G := (prod.fst : regular G ⨯ F ⟶ _).app (SingleObj.star G) z
    let y : (underlying G).obj F := (prod.snd : regular G ⨯ F ⟶ _).app (SingleObj.star G) z
    have h₁ : P.map (orbitMap (F := regular G) h) t' = t := by
      rw [← orbitMap_comp, Functor.map_comp_apply, ht']
      exact ConcreteCategory.congr_hom hl₁ PUnit.unit
    have h₂ : P.map (orbitMap y) t' = s := by
      rw [← orbitMap_comp, Functor.map_comp_apply, ht']
      exact ConcreteCategory.congr_hom hl₂ PUnit.unit
    obtain ⟨y', hy'⟩ := (ConcreteCategory.bijective_of_isIso (F.map (X := SingleObj.star G)
      (Y := SingleObj.star G) h)).2 y
    refine ⟨y', ?_⟩
    change P.map (orbitMap y') t = s
    rw [← h₁, ← Functor.map_comp_apply, orbitMap_comp, ← h₂]
    exact congrArg (fun k ↦ P.map (orbitMap k) t') hy'

end Point

/-! ### The category of points -/

variable (G)

/-- The direct image of the point of the topos of `G`-sets: the right adjoint of the functor which
sends a `G`-set to its underlying set. -/
def basePoint : OrdinaryGeometricMorphisms (Type u) (GroupSets G) :=
  ⟨evaluationRightAdjoint (Type u) (SingleObj.star G), underlying G,
    ⟨evaluationAdjunctionLeft (Type u) (SingleObj.star G)⟩, inferInstance⟩

/-- An element `g` acts on the inverse image functor `underlying G`, and so it acts on the direct
image in the opposite direction. -/
def pointsFunctor : (SingleObj G)ᵒᵖ ⥤ OrdinaryGeometricMorphisms (Type u) (GroupSets G) where
  obj _ := basePoint G
  map f := ObjectProperty.homMk (conjugateEquiv
    (evaluationAdjunctionLeft (Type u) (SingleObj.star G))
    (evaluationAdjunctionLeft (Type u) (SingleObj.star G)) ((evaluation _ _).map f.unop))
  map_id _ := by
    ext1
    exact (congrArg _ ((evaluation _ _).map_id _)).trans (conjugateEquiv_id _)
  map_comp f g := by
    ext1
    exact (congrArg _ ((evaluation _ _).map_comp _ _)).trans (conjugateEquiv_comp _ _ _ _ _).symm

/-- The natural endomorphisms of the underlying set functor are the actions of elements. -/
theorem bijective_evaluation_map : Function.Bijective fun g : SingleObj.star G ⟶ SingleObj.star G ↦
    ((evaluation (SingleObj G) (Type u)).map g : underlying G ⟶ underlying G) := by
  constructor
  · intro g g' h
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (regular G)) (1 : G)
    have e (k : G) :
        (regular G).map (X := SingleObj.star G) (Y := SingleObj.star G) k (1 : G) = k := mul_one k
    exact (e g).symm.trans (h'.trans (e g'))
  · intro α
    refine ⟨α.app (regular G) (1 : G), ?_⟩
    ext F x
    have h := ConcreteCategory.congr_hom (α.naturality (orbitMap x)) (1 : G)
    have e : (orbitMap x).app (SingleObj.star G) (1 : G) = x := F.map_id_apply _ x
    exact h.symm.trans (congrArg (α.app F) e)

instance : (pointsFunctor G).IsEquivalence where
  faithful := ⟨fun {_ _ f f'} h ↦ Quiver.Hom.unop_inj ((bijective_evaluation_map G).1
    ((conjugateEquiv _ _).injective (congrArg (·.hom) h)))⟩
  full := ⟨fun {a b} φ ↦ by
    obtain ⟨g, hg⟩ := (bijective_evaluation_map G).2 ((conjugateEquiv
      (evaluationAdjunctionLeft (Type u) (SingleObj.star G))
      (evaluationAdjunctionLeft (Type u) (SingleObj.star G))).symm φ.hom)
    refine ⟨Quiver.Hom.op g, ?_⟩
    ext1
    exact (congrArg _ hg).trans (Equiv.apply_symm_apply _ _)⟩
  essSurj := ⟨fun ⟨R, P, ⟨adj⟩, hP⟩ ↦ by
    obtain ⟨t⟩ := nonempty_regular adj
    have (F : GroupSets G) : IsIso ((pointMap P t).app F) :=
      (isIso_iff_bijective _).2 (bijective_pointMap adj t F)
    have : IsIso (pointMap P t) := NatIso.isIso_of_isIso_app _
    exact ⟨op (SingleObj.star G), ⟨ObjectProperty.isoMk _ (conjugateIsoEquiv
      (evaluationAdjunctionLeft (Type u) (SingleObj.star G)) adj (asIso (pointMap P t)).symm)⟩⟩⟩

/-- **The points of the topos of `G`-sets.** The category of geometric morphisms from the topos of
sets to the topos of `G`-sets is equivalent to `G`, as a category with one object. -/
def pointsEquivalence : SingleObj G ≌ OrdinaryGeometricMorphisms (Type u) (GroupSets G) :=
  (Groupoid.invEquivalence _).trans (pointsFunctor G).asEquivalence

/-- Functors from a small category to sets form an ordinary topos. -/
theorem isOrdinaryTopos_functors (C : Type u) [SmallCategory C] :
    IsOrdinaryTopos.{u} (C ⥤ Type u) :=
  let e := (opOpEquivalence C).congrLeft (E := Type u)
  isOrdinaryTopos_iff_isLeftExactPresheafLocalization.2 ⟨Cᵒᵖ, inferInstance, e.functor, e.inverse,
    ⟨e.toAdjunction⟩, inferInstance, inferInstance, inferInstance⟩

/-- The `1`-topos of sets. -/
abbrev setsTopos : SSet.{u + 1} := nerve (AsSmall.{u + 1} (Type u))

/-- The `1`-topos of `G`-sets. -/
abbrev groupSetsTopos : SSet.{u + 1} := nerve (AsSmall.{u + 1} (GroupSets G))

theorem isNTopos_one_setsTopos : IsNTopos.{u, u + 1} 1 setsTopos.{u} :=
  isNTopos_one_nerve_asSmall_iff.{u, u + 1, u, u + 1}.2
    (isOrdinaryTopos_of_equivalence Functor.equiv.symm
      (isOrdinaryTopos_functors (Discrete PUnit.{u + 1})))

theorem isNTopos_one_groupSetsTopos : IsNTopos.{u, u + 1} 1 (groupSetsTopos G) :=
  isNTopos_one_nerve_asSmall_iff.{u, u + 1, u, u + 1}.2
    (isOrdinaryTopos_of_equivalence AsSmall.equiv.congrLeft
      (isOrdinaryTopos_functors (AsSmall.{u} (SingleObj G))))

/-- **The points of the `1`-topos of `G`-sets.** The ∞-category `Fun_*(Set, G-Set)` is equivalent to
the classifying space of `G`. -/
theorem exists_points_groupSets_equivalence :
    ∃ θ : (geometricMorphisms setsTopos.{u} (groupSetsTopos G) : SSet.{u + 1}) ⟶
      nerve (AsSmall.{u + 1} (SingleObj G)), categoricalEquivalences θ := by
  have : HasFiniteLimits (AsSmall.{u + 1} (GroupSets G)) :=
    ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence AsSmall.equiv.inverse⟩
  obtain ⟨Θ, -⟩ := exists_nerve_ordinaryGeometricMorphisms_iso (AsSmall.{u + 1} (Type u))
    (AsSmall.{u + 1} (GroupSets G))
  let W : OrdinaryGeometricMorphisms (AsSmall.{u + 1} (Type u)) (AsSmall.{u + 1} (GroupSets G)) ≌
      AsSmall.{u + 1} (SingleObj G) :=
    ((ordinaryGeometricMorphismsCongr AsSmall.equiv.symm AsSmall.equiv.symm).trans
      (pointsEquivalence G).symm).trans AsSmall.equiv
  exact ⟨Θ.inv ≫ nerveMap W.functor, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences_nerveMap W.functor)⟩

end

end HigherToposTheoryExamples.OneTopoiGeometricMorphisms
