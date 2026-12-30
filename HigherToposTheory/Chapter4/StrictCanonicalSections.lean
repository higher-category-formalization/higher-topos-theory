module

public import HigherToposTheory.Chapter4.GroupRelativeNerveSections
public import HigherToposTheory.Chapter4.StrictKanLimitCones
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne

import all HigherToposTheory.Chapter4.StrictKanLimitCones

/-!
# Canonical families of sections of strict diagrams

A natural family from a constant simplicial presheaf to a strict diagram
induces maps into the actual relative-nerve section spaces. Restriction and
transposition along the ordinary indexing nerve preserve these families.
These comparisons identify the canonical apex map used in the strict
Kan limit-cone criterion.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory hiding lift
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory
namespace RelativeNerve

universe u
variable {C : Type u} [SmallCategory C]

/-- The canonical natural transformation representing families that do not depend on the free coordinate. -/
def constFamily (P F : C ⥤ SSet.{u}) {A : SSet.{u}}
    (t : (Functor.const C).obj A ⟶ F) : presheafTensor P A ⟶ F where
  app c := CartesianMonoidalCategory.snd (P.obj c) A ≫ t.app c
  naturality c d a := by
    change (P.map a ▷ A) ≫ CartesianMonoidalCategory.snd (P.obj d) A ≫ t.app d =
      (CartesianMonoidalCategory.snd (P.obj c) A ≫ t.app c) ≫ F.map a
    rw [whiskerRight_snd_assoc, Category.assoc, ← t.naturality, Functor.const_obj_map]
    exact congrArg (fun z : A ⟶ F.obj d => CartesianMonoidalCategory.snd (P.obj c) A ≫ z) (Category.id_comp _).symm

/-- The map into actual sections given by a constant family on the index diagram. -/
def constFamilySection (X : Over (nerve C)) {F : C ⥤ SSet.{u}} {A : SSet.{u}}
    (t : (Functor.const C).obj A ⟶ F) : A ⟶ sectionSpace (relativeNerveProjection F) X.hom :=
  tensorHomEquivSections X F A (constFamily (leftAdjointFunctor.obj X) F t)

/-- Restriction of constant section families along an actual map over the indexing nerve. -/
theorem constFamilySection_restrict {X Y : Over (nerve C)} (f : X ⟶ Y)
    {F : C ⥤ SSet.{u}} {A : SSet.{u}} (t : (Functor.const C).obj A ⟶ F) :
    constFamilySection Y t ≫ (sectionSpaceFunctor (relativeNerveProjection F)).map f.op =
      constFamilySection X t := by
  rw [constFamilySection, ← tensorHomEquivSections_precomp]
  congr 1

open GroupRelativeNerve

/-- The generic relative-nerve constant family is exactly the native homogeneous
model's constant EG family. -/
theorem constFamilySection_groupIso (G : Type) [Group G] {F : SingleObj G ⥤ SSet.{0}}
    {A : SSet.{0}} (t : (Functor.const (SingleObj G)).obj A ⟶ F) :
    groupEquivariantMappingConstant G t ≫ (groupSectionSpaceIso G F).inv =
      constFamilySection (groupNerveIdentity G) t := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  let X := groupNerveIdentity G
  let z := (groupEGMappingIso G F).inv.app k ((groupEquivariantMappingConstant G t).app k x)
  let z' := (groupFreeEGMappingIso G F).inv.app k z
  change SSet.yonedaEquiv.symm ((leftAdjointMappingSpaceIso X F).hom.app k z') =
    SSet.yonedaEquiv.symm ((constFamilySection X t).app k x)
  rw [yonedaEquiv_symm_leftAdjointMappingSpaceIso_hom, ← SSet.yonedaEquiv_symm_comp,
    constFamilySection, ← tensorHomEquivSections_parameter]
  congr 1


/-- The strict point fiber reads the section family at the unique point. -/
theorem pointSectionSpaceIso_family {E S T : SSet.{u}} (p : E ⟶ S) (x : Δ[0] ⟶ S)
    (g : T ⟶ sectionSpace p x) :
    g ≫ (pointSectionSpaceIso p x).hom ≫ pullback.fst p x =
      CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (sectionSpaceHomEquiv p x T g).val := by
  rw [pointSectionSpaceIso_hom_fst, pointCotensorNatIso_hom_app]
  change _ = _ ≫ MonoidalClosed.uncurry
    (g ≫ pullback.fst ((ihom Δ[0]).map p) (functionSpaceDiagramPoint x))
  rw [MonoidalClosed.uncurry_eq]
  simp only [← Category.assoc]
  apply congrArg (· ≫ (ihom.ev Δ[0]).app E)
  apply CartesianMonoidalCategory.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp, Category.comp_id]



/-- The relative simplex of the canonical constant family has the given base
chain and uses the actual cone maps on every initial segment. -/
def constFamilySimplex {F : C ⥤ SSet.{u}} {A : SSet.{u}} (t : (Functor.const C).obj A ⟶ F)
    {n : ℕ} (σ : ComposableArrows C n) (x : A _⦋n⦌) : Simplex F n where
  base := σ
  value j := SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
    SSet.yonedaEquiv.symm x ≫ t.app (σ.obj j)
  compatible {i j} h := by
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, prefixInclusion_comp]
    simp only [Category.assoc]
    rw [← t.naturality (σ.map (homOfLE h)), Functor.const_obj_map]
    exact congrArg (fun f : A ⟶ F.obj (σ.obj j) =>
      SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ i.isLt)) ≫ SSet.yonedaEquiv.symm x ≫ f)
      (Category.id_comp _).symm

set_option maxHeartbeats 800000 in
/-- The actual family represented by the canonical section map has the
literal simplex formula of `constFamilySimplex`. -/
theorem constFamilySection_family_app (X : Over (nerve C)) {F : C ⥤ SSet.{u}} {A : SSet.{u}}
    (t : (Functor.const C).obj A ⟶ F) (d : SimplexCategoryᵒᵖ) (x : X.left.obj d) (a : A.obj d) :
    ((sectionSpaceHomEquiv (relativeNerveProjection F) X.hom A (constFamilySection X t)).val.app d)
      (x, a) = constFamilySimplex t (X.hom.app d x) a := by
  rw [constFamilySection, sectionSpaceHomEquiv_tensorHomEquivSections, Adjunction.homEquiv_unit]
  let Y := overTensor X A
  let α := (leftAdjointTensorIso X A).hom ≫ constFamily (leftAdjointFunctor.obj X) F t
  let w : Y.left.obj d := (x, a)
  let σ : ComposableArrows C d.unop.len := X.hom.app d x
  change (relativeNerveMap α).app d (unitSimplex Y w σ rfl) = _
  refine Simplex.ext_value rfl ?_
  intro j
  apply heq_of_eq
  let δ := prefixInclusion (Nat.le_of_lt_succ j.isLt)
  let q : ((leftAdjointFunctor.obj Y).obj (σ.obj j)).obj (op ⦋j.val⦌) :=
    prefixGenerator Y w σ rfl j
  change SSet.yonedaEquiv.symm q ≫ α.app (σ.obj j) =
    SSet.stdSimplex.map δ ≫ SSet.yonedaEquiv.symm a ≫ t.app (σ.obj j)
  have hq : (α.app (σ.obj j)).app (op ⦋j.val⦌) q = (t.app (σ.obj j)).app _ (A.map δ.op a) := rfl
  rw [SSet.yonedaEquiv_symm_comp, hq, ← SSet.yonedaEquiv_symm_comp]
  have hnat := SSet.yonedaEquiv_symm_naturality_left δ a
  change SSet.stdSimplex.map δ ≫ SSet.yonedaEquiv.symm a =
    SSet.yonedaEquiv.symm (A.map δ.op a) at hnat
  rw [← hnat, Category.assoc]

/-- Canonical constant sections over an object evaluate to the literal cone map. -/
theorem constFamilySection_point_fst {F : C ⥤ SSet.{u}} {A : SSet.{u}}
    (t : (Functor.const C).obj A ⟶ F) (c : C) :
    constFamilySection (Over.mk (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve C)) t ≫
      (pointSectionSpaceIso (relativeNerveProjection F) _).hom ≫
      pullback.fst _ _ = t.app c ≫ relativeNerveFiberInclusion F c := by
  rw [pointSectionSpaceIso_family, constFamilySection, sectionSpaceHomEquiv_tensorHomEquivSections,
    Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let X : Over (nerve C) := Over.mk (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve C)
  let Y := overTensor X A
  let α := (leftAdjointTensorIso X A).hom ≫ constFamily (leftAdjointFunctor.obj X) F t
  let w : Y.left.obj d := ((SSet.stdSimplex.isTerminalObj₀.from A).app d x, x)
  change (relativeNerveMap α).app d (unitSimplex Y w _ rfl) =
    RelativeNerve.constantBaseSimplex F c d.unop ((t.app c).app d x)
  refine RelativeNerve.Simplex.ext_value rfl ?_
  intro j
  apply heq_of_eq
  let δ := prefixInclusion (Nat.le_of_lt_succ j.isLt)
  let σ : ComposableArrows C d.unop.len := (Functor.const _).obj c
  change SSet.yonedaEquiv.symm (prefixGenerator Y w σ rfl j) ≫ α.app c =
    SSet.stdSimplex.map δ ≫ SSet.yonedaEquiv.symm ((t.app c).app d x)
  let q : ((leftAdjointFunctor.obj Y).obj c).obj (op ⦋j.val⦌) := prefixGenerator Y w σ rfl j
  change SSet.yonedaEquiv.symm q ≫ α.app c = _
  have hq : (α.app c).app (op ⦋j.val⦌) q = (t.app c).app _ (A.map δ.op x) := rfl
  have hn : (t.app c).app _ (A.map δ.op x) = (F.obj c).map δ.op ((t.app c).app d x) :=
    (t.app c).naturality_apply δ.op x
  rw [SSet.yonedaEquiv_symm_comp, hq, hn, ← SSet.yonedaEquiv_symm_naturality_left]


/-- Evaluation of the generic canonical section over a vertex is its literal
component, with the actual point section space and original relative fiber. -/
theorem constFamilySection_point {F : C ⥤ SSet.{u}} {A : SSet.{u}}
    (t : (Functor.const C).obj A ⟶ F) (c : C) :
    constFamilySection (Over.mk (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve C)) t ≫
      (pointSectionSpaceIso (relativeNerveProjection F) _).hom ≫ (relativeNerveFiberIso F c).hom = t.app c := by
  have he : constFamilySection (Over.mk (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve C)) t ≫
      (pointSectionSpaceIso (relativeNerveProjection F) _).hom = t.app c ≫ (relativeNerveFiberIso F c).inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, constFamilySection_point_fst, Category.assoc, relativeNerveFiberIso,
        Iso.symm_inv]
      exact congrArg (fun f : F.obj c ⟶ relativeNerve F => t.app c ≫ f)
        (isPullback_relativeNerveFiber F c).isoPullback_hom_fst.symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, he, Category.assoc, Iso.inv_hom_id, Category.comp_id]

local instance : simplicialGeometricWeakEquivalences.{u}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- If the indexing category has an initial object and the canonical family
is an isomorphism at that object, its section-valued map is a weak equivalence. -/
theorem constFamilySection_weak_of_initial {F : C ⥤ SSet.{u}} {A : SSet.{u}}
    (t : (Functor.const C).obj A ⟶ F) (hF : ∀ c, (F.obj c).KanComplex)
    (c : C) (hc : Limits.IsInitial c) [IsIso (t.app c)] :
    simplicialGeometricWeakEquivalences (constFamilySection (Over.mk (𝟙 (nerve C))) t) := by
  let p := relativeNerveProjection F
  let v : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (nerveEquiv.symm c)
  let X := Over.mk (𝟙 (nerve C))
  let Y := Over.mk v
  let i : Y ⟶ X := Over.homMk v (Category.comp_id _)
  let a := (sectionSpaceFunctor p).map i.op
  have hv : leftAnodyneExtensions v :=
    ((HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial c).2 ⟨hc⟩).leftAnodyneExtensions_point
  have hp : leftFibrations p := leftFibrations_relativeNerveProjection F hF
  have ha : simplicialGeometricWeakEquivalences a := by
    change simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction v p (𝟙 (nerve C)) ≫ eqToHom (congrArg (sectionSpace p) (Category.comp_id v)))
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((isLeftCofinal_of_leftAnodyne hv).hasSimplicialHomotopyInverse_restriction hp (𝟙 _)))
      (simplicialGeometricWeakEquivalences.of_isIso _)
  let : IsIso (constFamilySection Y t) := by
    let e := pointSectionSpaceIso p v ≪≫ relativeNerveFiberIso F c
    have he : constFamilySection Y t ≫ e.hom = t.app c := constFamilySection_point t c
    let : IsIso (constFamilySection Y t ≫ e.hom) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_right _ e.hom
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ ha
    (by rw [constFamilySection_restrict i t]; exact simplicialGeometricWeakEquivalences.of_isIso (constFamilySection Y t))


section Reindex

variable {D : Type u} [SmallCategory D]
variable {B : SSet.{u}} (Q : D ⥤ C) (F : C ⥤ SSet.{u}) (b : B ⟶ nerve D)

/-- Reindexing a relative nerve identifies actual families of sections over
the two corresponding base diagrams, by the native pullback. -/
def sectionReindexFamilyEquiv (T : SSet.{u}) :
    (T ⟶ sectionSpace (relativeNerveProjection (Q ⋙ F)) b) ≃
      (T ⟶ sectionSpace (relativeNerveProjection F) (b ≫ nerveMap Q)) := by
  let P := isPullback_relativeNerveReindex Q F
  refine (sectionSpaceHomEquiv _ _ _).trans (Equiv.trans ?_ (sectionSpaceHomEquiv _ _ _).symm)
  refine {
    toFun := fun f => ⟨f.val ≫ relativeNerveReindex Q F, ?_⟩
    invFun := fun f => ⟨P.lift f.val (CartesianMonoidalCategory.fst _ _ ≫ b) ?_, P.lift_snd _ _ _⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [Category.assoc, P.w, ← Category.assoc, f.property, Category.assoc]
  · rw [f.property, Category.assoc]
  · intro f
    apply Subtype.ext
    apply P.hom_ext
    · exact P.lift_fst _ _ _
    · rw [P.lift_snd, f.property]
  · intro f
    apply Subtype.ext
    exact P.lift_fst _ _ _

/-- In families, the forward reindexing equivalence is literal relative-nerve
reindexing on the total section map. -/
theorem sectionReindexFamilyEquiv_val (T : SSet.{u})
    (s : T ⟶ sectionSpace (relativeNerveProjection (Q ⋙ F)) b) :
    (sectionSpaceHomEquiv (relativeNerveProjection F) (b ≫ nerveMap Q) T
      (sectionReindexFamilyEquiv Q F b T s)).val =
        (sectionSpaceHomEquiv (relativeNerveProjection (Q ⋙ F)) b T s).val ≫ relativeNerveReindex Q F := by
  simp only [sectionReindexFamilyEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The equivalence of section families is natural in the parameter. -/
theorem sectionReindexFamilyEquiv_parameter {T L : SSet.{u}} (a : T ⟶ L)
    (s : L ⟶ sectionSpace (relativeNerveProjection (Q ⋙ F)) b) :
    sectionReindexFamilyEquiv Q F b T (a ≫ s) = a ≫ sectionReindexFamilyEquiv Q F b L s := by
  apply (sectionSpaceHomEquiv (relativeNerveProjection F) (b ≫ nerveMap Q) T).injective
  apply Subtype.ext
  rw [sectionReindexFamilyEquiv_val, sectionSpaceHomEquiv_comp_parameter,
    sectionSpaceHomEquiv_comp_parameter, sectionReindexFamilyEquiv_val, Category.assoc]

/-- The actual simplicial section spaces identify after ordinary reindexing. -/
def sectionReindexIso : sectionSpace (relativeNerveProjection (Q ⋙ F)) b ≅
    sectionSpace (relativeNerveProjection F) (b ≫ nerveMap Q) where
  hom := sectionReindexFamilyEquiv Q F b _ (𝟙 _)
  inv := (sectionReindexFamilyEquiv Q F b _).symm (𝟙 _)
  hom_inv_id := by
    apply (sectionReindexFamilyEquiv Q F b _).injective
    rw [sectionReindexFamilyEquiv_parameter (Q := Q) (F := F) (b := b),
      Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sectionReindexFamilyEquiv_parameter, Category.comp_id, Equiv.apply_symm_apply]

/-- Reindexing the section map of a constant family agrees with the same
constant family on the original diagram. -/
theorem constFamilySection_reindex {A : SSet.{u}} (t : (Functor.const C).obj A ⟶ F) :
    constFamilySection (Over.mk b) (Functor.whiskerLeft Q t) ≫ (sectionReindexIso Q F b).hom =
      constFamilySection (Over.mk (b ≫ nerveMap Q)) t := by
  change constFamilySection (Over.mk b) (Functor.whiskerLeft Q t) ≫
    sectionReindexFamilyEquiv Q F b _ (𝟙 _) = _
  rw [← sectionReindexFamilyEquiv_parameter, Category.comp_id]
  apply (sectionSpaceHomEquiv (relativeNerveProjection F) (b ≫ nerveMap Q) A).injective
  apply Subtype.ext
  rw [sectionReindexFamilyEquiv_val]
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x, a⟩
  change (relativeNerveReindex Q F).app k
    (((sectionSpaceHomEquiv (relativeNerveProjection (Q ⋙ F)) b A
      (constFamilySection (Over.mk b) (Functor.whiskerLeft Q t))).val.app k) (x, a)) =
    ((sectionSpaceHomEquiv (relativeNerveProjection F) (b ≫ nerveMap Q) A
      (constFamilySection (Over.mk (b ≫ nerveMap Q)) t)).val.app k) (x, a)
  have h₁ := constFamilySection_family_app (Over.mk b) (Functor.whiskerLeft Q t) k x a
  have h₂ := constFamilySection_family_app (Over.mk (b ≫ nerveMap Q)) t k x a
  have he : (relativeNerveReindex Q F).app k (constFamilySimplex (Functor.whiskerLeft Q t) (b.app k x) a) =
      constFamilySimplex t ((b ≫ nerveMap Q).app k x) a := rfl
  exact (congrArg (fun s : (relativeNerve (Q ⋙ F)).obj k => (relativeNerveReindex Q F).app k s) h₁).trans
    (he.trans h₂.symm)

end Reindex

/-- The native ordinary category formed by adjoining an initial point. -/
abbrev JoinPoint (D : Type) [SmallCategory D] := Join (Discrete PUnit.{1}) D

/-- The added initial point itself. -/
def joinPoint (D : Type) [SmallCategory D] : JoinPoint D := Join.left (Discrete.mk PUnit.unit)

/-- The native added point is initial. -/
def joinPointInitial (D : Type) [SmallCategory D] : Limits.IsInitial (joinPoint D) :=
  Limits.IsInitial.ofUniqueHom (fun Y => by
    cases Y with
    | left x => exact (Join.inclLeft _ _).map (eqToHom (Subsingleton.elim _ _))
    | right x => exact Join.edge _ _)
    (fun Y f => by
    cases Y with
    | left x => apply ULift.ext; exact Subsingleton.elim _ _
    | right x => exact PUnit.ext _ _)

/-- The actual cone in the join with apex the added point. -/
def joinCanonicalCone (D : Type) [SmallCategory D] : Cone (Join.inclRight (Discrete PUnit.{1}) D) where
  pt := joinPoint D
  π := {
    app x := Join.edge (Discrete.mk PUnit.unit) x
    naturality _ _ _ := PUnit.ext _ _ }

/-- A strict Kan diagram on the ordinary join with its initial point presents
an actual relative-nerve limit cone iff the canonical family on its base is
weakly equivalent to the apex value. -/
theorem isLimitDiagram_joinCanonicalCone_iff (D : Type) [SmallCategory D]
    (F : JoinPoint D ⥤ SSet.{0}) (hF : ∀ c, (F.obj c).KanComplex)
    {A : SSet.{0}} (t : (Functor.const (JoinPoint D)).obj A ⟶ F)
    [IsIso (t.app (joinPoint D))] :
    IsLimitDiagram (strictKanCone (nerveLeftCone (joinCanonicalCone D)) F hF) ↔
      simplicialGeometricWeakEquivalences
        (constFamilySection (Over.mk (nerveMap (Join.inclRight (Discrete PUnit.{1}) D))) t) := by
  let J := JoinPoint D
  let p := relativeNerveProjection F
  let c := nerveLeftCone (joinCanonicalCone D)
  let i := nerveMap (Join.inclRight (Discrete PUnit.{1}) D)
  have h0 : leftAnodyneExtensions (simplicialLeftConePoint.app (nerve D) ≫ c) := by
    rw [simplicialLeftConePoint_nerveLeftCone]
    exact ((HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial (joinPoint D)).2 ⟨joinPointInitial D⟩).leftAnodyneExtensions_point
  have hb : simplicialLeftConeDiagram.app (nerve D) ≫ c = i :=
    simplicialLeftConeDiagram_nerveLeftCone (joinCanonicalCone D)
  have hc := isLimitDiagram_strictKanCone_comp_iff c h0 (𝟙 (nerve J)) F hF
  rw [Category.comp_id, hb] at hc
  rw [hc]
  let X := Over.mk (𝟙 (nerve J))
  let Y := Over.mk i
  let f : Y ⟶ X := Over.homMk i (Category.comp_id _)
  have hw := constFamilySection_weak_of_initial t hF (joinPoint D) (joinPointInitial D)
  have hres := constFamilySection_restrict f t
  have hh : simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p (𝟙 (nerve J))) ↔
      simplicialGeometricWeakEquivalences ((sectionSpaceFunctor p).map f.op) := by
    change _ ↔ simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction i p (𝟙 (nerve J)) ≫ eqToHom
        (congrArg (sectionSpace p) (Category.comp_id i)))
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).symm
  have hi : leftFibrations p := leftFibrations_relativeNerveProjection F hF
  refine Iff.trans ?_ (hh.trans ?_)
  · change HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (𝟙 (nerve J))) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p (𝟙 (nerve J)))
    exact (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _
      (kanComplex_sectionSpace_left hi (𝟙 (nerve J))) (kanComplex_sectionSpace_left hi (i ≫ 𝟙 (nerve J)))
      (sectionSpaceRestriction i p (𝟙 (nerve J)))).symm.trans
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).symm
  · constructor
    · intro h
      rw [← hres]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hw h
    · intro h
      apply simplicialGeometricWeakEquivalences.of_precomp _ _ hw
      rw [hres]
      exact h


/-- The diagram on the native join associated to an ordinary cone. -/
def ordinaryConeOnJoin {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) : JoinPoint D ⥤ C :=
  Join.mkFunctor ((Functor.const _).obj t.pt) G
    { app x := t.π.app x.2
      naturality _ _ f := t.π.naturality f.2 }

/-- The canonical family on the native join, mapped by the actual given cone and diagram. -/
def ordinaryConeJoinFamily {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) (F : C ⥤ SSet.{0}) :
    (Functor.const (JoinPoint D)).obj (F.obj ((ordinaryConeOnJoin t).obj (joinPoint D))) ⟶ ordinaryConeOnJoin t ⋙ F where
  app x := F.map ((ordinaryConeOnJoin t).map ((joinPointInitial D).to x))
  naturality x y f := by
    change 𝟙 _ ≫ _ = _ ≫ F.map ((ordinaryConeOnJoin t).map f)
    rw [Category.id_comp, ← F.map_comp, ← Functor.map_comp]
    exact congrArg (fun g : joinPoint D ⟶ y => F.map ((ordinaryConeOnJoin t).map g))
      ((joinPointInitial D).hom_ext _ _)

/-- The original ordinary cone is the image of the canonical cone in its join. -/
theorem ordinaryConeOnJoin_nerve {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) :
    nerveLeftCone (joinCanonicalCone D) ≫ nerveMap (ordinaryConeOnJoin t) = nerveLeftCone t := by
  rw [nerveLeftCone_nerveMap]
  have he : (Join.inclRight (Discrete PUnit.{1}) D) ⋙ ordinaryConeOnJoin t = G := rfl
  rfl

/-- Generic strict Kan cone criterion in the explicit ordinary join. -/
theorem isLimitDiagram_ordinaryCone_iff_joinFamily {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) (F : C ⥤ SSet.{0}) (hF : ∀ c, (F.obj c).KanComplex) :
    IsLimitDiagram (strictKanCone (nerveLeftCone t) F hF) ↔
      simplicialGeometricWeakEquivalences
        (constFamilySection (Over.mk (nerveMap (Join.inclRight (Discrete PUnit.{1}) D))) (ordinaryConeJoinFamily t F)) := by
  let H := ordinaryConeOnJoin t
  have he : strictKanCone (nerveLeftCone t) F hF =
      strictKanCone (nerveLeftCone (joinCanonicalCone D)) (H ⋙ F) (fun x => hF (H.obj x)) := by
    rw [← ordinaryConeOnJoin_nerve t, strictKanCone, Functor.map_comp, Category.assoc,
      strictKanDiagramNerve_restrict]
    rfl
  rw [he]
  have ht : (ordinaryConeJoinFamily t F).app (joinPoint D) = 𝟙 ((H ⋙ F).obj (joinPoint D)) := by
    change F.map (H.map ((joinPointInitial D).to (joinPoint D))) = _
    rw [(joinPointInitial D).hom_ext ((joinPointInitial D).to (joinPoint D)) (𝟙 _)]
    exact (H ⋙ F).map_id _
  let : IsIso ((ordinaryConeJoinFamily t F).app (joinPoint D)) := by
    rw [ht]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  exact isLimitDiagram_joinCanonicalCone_iff D (H ⋙ F) _ _


/-- The actual family of maps from the apex to the values of a strict diagram
along an ordinary cone. -/
def ordinaryConeFamily {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) (F : C ⥤ SSet.{0}) :
    (Functor.const D).obj (F.obj t.pt) ⟶ G ⋙ F where
  app x := F.map (t.π.app x)
  naturality x y f := by
    change 𝟙 _ ≫ F.map (t.π.app y) = _ ≫ F.map (G.map f)
    rw [Category.id_comp, ← F.map_comp]
    exact congrArg F.map ((Category.id_comp _).symm.trans (t.π.naturality f))

/-- The canonical family restricts to the actual original cone on the base diagram. -/
theorem ordinaryConeJoinFamily_restrict {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) (F : C ⥤ SSet.{0}) :
    Functor.whiskerLeft (Join.inclRight (Discrete PUnit.{1}) D) (ordinaryConeJoinFamily t F) = ordinaryConeFamily t F := by
  apply NatTrans.ext
  funext d
  change F.map ((ordinaryConeOnJoin t).map ((joinPointInitial D).to (Join.right d))) = F.map (t.π.app d)
  have h : (joinPointInitial D).to (Join.right d) = Join.edge (Discrete.mk PUnit.unit) d := PUnit.ext _ _
  rw [h]
  rfl

/-- Generic criterion given the actual reindexing iso and its compatibility
with the canonical family. These are the independently checked native
`sectionReindexIso` and `constFamilySection_reindex` lemmas in the Book. -/
theorem isLimitDiagram_ordinaryCone_iff_constFamily_of_reindex {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) (F : C ⥤ SSet.{0}) (hF : ∀ c, (F.obj c).KanComplex)
    (e : sectionSpace (relativeNerveProjection (Join.inclRight (Discrete PUnit.{1}) D ⋙ (ordinaryConeOnJoin t ⋙ F)))
        (𝟙 (nerve D)) ≅ sectionSpace (relativeNerveProjection (ordinaryConeOnJoin t ⋙ F))
        (nerveMap (Join.inclRight (Discrete PUnit.{1}) D)))
    (he : constFamilySection (Over.mk (𝟙 (nerve D)))
        (Functor.whiskerLeft (Join.inclRight (Discrete PUnit.{1}) D) (ordinaryConeJoinFamily t F)) ≫ e.hom =
      constFamilySection (Over.mk (nerveMap (Join.inclRight (Discrete PUnit.{1}) D))) (ordinaryConeJoinFamily t F)) :
    IsLimitDiagram (strictKanCone (nerveLeftCone t) F hF) ↔
      simplicialGeometricWeakEquivalences (constFamilySection (Over.mk (𝟙 (nerve D))) (ordinaryConeFamily t F)) := by
  rw [isLimitDiagram_ordinaryCone_iff_joinFamily t F hF, ← he, ordinaryConeJoinFamily_restrict]
  exact simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _

/-- Change an extensionally equal indexing map without changing the
canonical section family. -/
theorem constFamilySection_rebase {F : C ⥤ SSet.{u}} {A B : SSet.{u}}
    {b b' : B ⟶ nerve C} (h : b = b') (t : (Functor.const C).obj A ⟶ F) :
    constFamilySection (Over.mk b) t ≫ eqToHom (congrArg (sectionSpace (relativeNerveProjection F)) h) =
      constFamilySection (Over.mk b') t := by
  subst b'
  rw [eqToHom_refl, Category.comp_id]

/-- A strict ordinary cone of native Kan complexes is a limit cone in spaces
exactly when its literal cone family induces a weak equivalence from the apex
to the actual relative-nerve section space over the base category. -/
theorem isLimitDiagram_ordinaryCone_iff_constFamily {C D : Type} [SmallCategory C] [SmallCategory D]
    {G : D ⥤ C} (t : Cone G) (F : C ⥤ SSet.{0}) (hF : ∀ c, (F.obj c).KanComplex) :
    IsLimitDiagram (strictKanCone (nerveLeftCone t) F hF) ↔
      simplicialGeometricWeakEquivalences (constFamilySection (Over.mk (𝟙 (nerve D))) (ordinaryConeFamily t F)) := by
  let Q := Join.inclRight (Discrete PUnit.{1}) D
  let H := ordinaryConeOnJoin t ⋙ F
  let b := 𝟙 (nerve D)
  let e := sectionReindexIso Q H b ≪≫ eqToIso (congrArg (sectionSpace (relativeNerveProjection H))
    (Category.id_comp (nerveMap Q)))
  apply isLimitDiagram_ordinaryCone_iff_constFamily_of_reindex t F hF e
  change constFamilySection (Over.mk b) (Functor.whiskerLeft Q (ordinaryConeJoinFamily t F)) ≫
    (sectionReindexIso Q H b).hom ≫ eqToHom (congrArg (sectionSpace (relativeNerveProjection H))
      (Category.id_comp (nerveMap Q))) = _
  rw [← Category.assoc, constFamilySection_reindex]
  exact constFamilySection_rebase (Category.id_comp _) _

end RelativeNerve
end HigherToposTheory
