module

public import HigherToposTheory.Chapter2.FiberInitialSubcomplex
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiber
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Fiberwise colimit extensions

[HTT Proposition 4.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=265),
April 2017, printed pp. 247–248. Relative fat-join extensions that are
colimit diagrams in the strict vertex fibers form a contractible Kan
complex.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv
  sectionSpaceHomEquiv_comp_parameter functionSpaceDiagramPoint HasSimplicialHomotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

noncomputable section

variable {S : SSet.{u}} {K Y Z : Over S}

/-- The actual diagram between the strict fibers over a vertex of the base. -/
abbrev vertexDiagram (p : K ⟶ Y) (s : S _⦋0⦌) :=
  ((Over.pullback (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).map p).left

/-- The vertex of the base below a vertex of an object of the slice. -/
abbrev baseVertexMap (z : Z.left _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ S :=
  SSet.const (Z.hom.app (op ⦋0⦌) z)

private def vertexLift (z : Z.left _⦋0⦌) :
    Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) ⟶
      (Over.pullback (baseVertexMap z)).obj Z := by
  let t : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have ht : SSet.const z ≫ Z.hom = t ≫ baseVertexMap z := by
    rw [SSet.const_comp]
    have he : t = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, Category.id_comp]
  exact Over.homMk (pullback.lift (SSet.const z) t ht) (pullback.lift_snd _ _ _)

/-- Restrict a relative fat-join extension to the vertex of its free parameter.
This pulls back the given extension and restricts its free factor to the point. -/
def restrictExtension (d : RelativeFatJoin.obj K Z ⟶ Y) (z : Z.left _⦋0⦌) :
    fatJoin ((Over.pullback (baseVertexMap z)).obj K).left (Δ[0] : SSet.{u}) ⟶
      ((Over.pullback (baseVertexMap z)).obj Y).left :=
  let F := Over.pullback (baseVertexMap z)
  (RelativeFatJoin.terminalIso (F.obj K)
    (Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})))
    SSet.stdSimplex.isTerminalObj₀).inv ≫
    (RelativeFatJoin.mapRight (F.obj K) _ (vertexLift z)).left ≫
    (RelativeFatJoin.baseChangeIso K Z (baseVertexMap z)).hom.left ≫ (F.map d).left

theorem fatJoinInl_restrictExtension (p : K ⟶ Y) (d : RelativeFatJoin.obj K Z ⟶ Y)
    (hd : RelativeFatJoin.inlOver K Z ≫ d = p) (z : Z.left _⦋0⦌) :
    fatJoinInl _ _ ≫ restrictExtension d z = vertexDiagram p (Z.hom.app (op ⦋0⦌) z) := by
  let F := Over.pullback (baseVertexMap z)
  let T := Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
  have e : RelativeFatJoin.inl (F.obj K) T ≫
      (RelativeFatJoin.terminalIso (F.obj K) T SSet.stdSimplex.isTerminalObj₀).hom =
        fatJoinInl (F.obj K).left (Δ[0] : SSet.{u}) :=
    RelativeFatJoin.inl_terminalIso (F.obj K) T SSet.stdSimplex.isTerminalObj₀
  have ei : fatJoinInl (F.obj K).left (Δ[0] : SSet.{u}) ≫
      (RelativeFatJoin.terminalIso (F.obj K) T SSet.stdSimplex.isTerminalObj₀).inv =
      (RelativeFatJoin.inlOver (F.obj K) T).left := by
    rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (RelativeFatJoin.inlOver_left _ _).symm
  unfold restrictExtension
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ei]
  change (((RelativeFatJoin.inlOver (F.obj K) T ≫
    RelativeFatJoin.mapRight (F.obj K) T (vertexLift z)) ≫
    (RelativeFatJoin.baseChangeIso K Z (baseVertexMap z)).hom) ≫ F.map d).left = _
  rw [RelativeFatJoin.inlOver_mapRight, RelativeFatJoin.inl_baseChangeIso, ← Functor.map_comp, hd]

private theorem vertexLift_map_eq {p : K ⟶ Y} (a : Z ⟶ obj p) (z : Z.left _⦋0⦌) :
    SSet.yonedaEquiv ((vertexLift z ≫ (Over.pullback (baseVertexMap z)).map a).left) =
      strictFiberVertex (obj p).hom (a.left.app (op ⦋0⦌) z)
        (ConcreteCategory.congr_hom (congr_app (Over.w a) (op ⦋0⦌)) z) := by
  let s := baseVertexMap z
  let : Mono s := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hi : Mono ((pullback.fst (obj p).hom s).app (op ⦋0⦌)) :=
    (NatTrans.mono_iff_mono_app (pullback.fst (obj p).hom s)).1 inferInstance _
  apply (mono_iff_injective ((pullback.fst (obj p).hom s).app (op ⦋0⦌))).1 hi
  rw [strictFiberVertex_fst, ← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv ((vertexLift z).left ≫
    ((Over.pullback s).map a).left ≫ pullback.fst (obj p).hom s) = _
  have ha : ((Over.pullback s).map a).left ≫ pullback.fst (obj p).hom s =
      pullback.fst Z.hom s ≫ a.left := by
    change (pullback.lift (pullback.fst Z.hom s ≫ a.left) (pullback.snd Z.hom s) _) ≫
      pullback.fst (obj p).hom s = _
    exact pullback.lift_fst _ _ _
  have hz : (vertexLift z).left ≫ pullback.fst Z.hom s = SSet.const z :=
    pullback.lift_fst _ _ _
  rw [ha, ← Category.assoc, hz, SSet.const_comp, SSet.yonedaEquiv_const]

/-- The strict-fiber comparison acts on the represented cone by restricting
the actual relative fat-join extension. -/
theorem restrictExtension_extend {p : K ⟶ Y} (a : Z ⟶ obj p) (z : Z.left _⦋0⦌) :
    restrictExtension (extend p a) z =
      (fatUndercategorySimplexEquiv (vertexDiagram p (Z.hom.app (op ⦋0⦌) z)) ⦋0⦌
        ((vertexIso p (baseVertexMap z)).hom.app (op ⦋0⦌)
          (strictFiberVertex (obj p).hom (a.left.app (op ⦋0⦌) z)
            (ConcreteCategory.congr_hom (congr_app (Over.w a) (op ⦋0⦌)) z)))).val := by
  let F := Over.pullback (baseVertexMap z)
  let T := Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
  let b : T ⟶ F.obj (obj p) := vertexLift z ≫ F.map a
  let t := b ≫ (baseChangeIso (baseVertexMap z) p).hom
  rw [← vertexLift_map_eq a z, ← SSet.yonedaEquiv_comp, vertexIso_hom, ← Category.assoc]
  change _ = (fatUndercategorySimplexEquiv (F.map p).left ⦋0⦌
    (SSet.yonedaEquiv (t.left ≫ (terminalIso SSet.stdSimplex.isTerminalObj₀ (F.map p)).hom))).val
  rw [← fatUndercategoryHomEquiv_stdSimplex, homEquiv_terminalIso]
  have ht : (Over.homMk t.left (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) : T ⟶
      obj (F.map p)) = t := Over.OverMorphism.ext rfl
  rw [ht]
  have hc : extend (F.map p) t = RelativeFatJoin.mapRight (F.obj K) T (vertexLift z) ≫
      (RelativeFatJoin.baseChangeIso K Z (baseVertexMap z)).hom ≫ F.map (extend p a) := by
    rw [show t = vertexLift z ≫ (F.map a ≫ (baseChangeIso (baseVertexMap z) p).hom) from
      Category.assoc _ _ _, extend_naturality, extend_baseChange]
  rw [hc]
  rfl

/-- A relative extension is fiberwise colimiting when every restriction to a
vertex of the free parameter is initial in the corresponding fat undercategory. -/
def IsFiberwiseColimitExtension (p : K ⟶ Y)
    (d : {d : RelativeFatJoin.obj K Z ⟶ Y // RelativeFatJoin.inlOver K Z ≫ d = p}) : Prop :=
  ∀ z : Z.left _⦋0⦌,
    SimplicialMap.IsHInitial
      ((fatUndercategorySimplexEquiv (vertexDiagram p (Z.hom.app (op ⦋0⦌) z)) ⦋0⦌).symm
        ⟨restrictExtension d.val z, fatJoinInl_restrictExtension p d.val d.property z⟩)

/-- The actual fiberwise colimit extensions of a fixed diagram. -/
abbrev FiberwiseColimitExtensions (p : K ⟶ Y) (Z : Over S) :=
  { d : {d : RelativeFatJoin.obj K Z ⟶ Y // RelativeFatJoin.inlOver K Z ≫ d = p} //
    IsFiberwiseColimitExtension p d }

/-- The fiberwise colimit condition on a represented extension is the ordinary
strongly initial condition on each vertex of its strict fiber. -/
theorem isFiberwiseColimitExtension_iff {p : K ⟶ Y} (hY : IsCartesianFibration Y.hom)
    (a : Z ⟶ obj p) :
    IsFiberwiseColimitExtension p (homEquiv p Z a) ↔
      ∀ z : Z.left _⦋0⦌, IsFiberInitial (obj p).hom (a.left.app (op ⦋0⦌) z) := by
  unfold IsFiberwiseColimitExtension
  apply forall_congr'
  intro z
  let s := Z.hom.app (op ⦋0⦌) z
  let e := vertexIso p (SSet.const s)
  let a₀ := strictFiberVertex (obj p).hom (a.left.app (op ⦋0⦌) z)
    (ConcreteCategory.congr_hom (congr_app (Over.w a) (op ⦋0⦌)) z)
  have ha₀ : (fatUndercategorySimplexEquiv (vertexDiagram p s) ⦋0⦌).symm
      ⟨restrictExtension (homEquiv p Z a).val z,
        fatJoinInl_restrictExtension p _ (homEquiv p Z a).property z⟩ =
      e.hom.app (op ⦋0⦌) a₀ := by
    apply (fatUndercategorySimplexEquiv (vertexDiagram p s) ⦋0⦌).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change restrictExtension (homEquiv p Z a).val z = _
    rw [homEquiv_apply_val]
    exact restrictExtension_extend a z
  rw [ha₀]
  let : InnerFibration Y.hom := hY.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  let : (((Over.pullback (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).obj Y).left).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd Y.hom (SSet.const s))
  let : (fatUndercategory (vertexDiagram p s)).Quasicategory :=
    quasicategory_fatUndercategory _
  rw [SimplicialMap.isHInitial_iff_isInitial, isFiberInitial_iff _ (s := s)]
  · exact (isInitial_iff_of_iso e a₀).symm

/-- The simplicial set of fiberwise colimit extensions over the fixed base. -/
abbrev fiberwiseColimitExtensionSpace (p : K ⟶ Y) : SSet.{u} :=
  sectionSpace (fiberInitialProjection (obj p).hom) (𝟙 S)

private def fiberInitialInclusion (p : K ⟶ Y) :
    Over.mk (fiberInitialProjection (obj p).hom) ⟶ obj p :=
  Over.homMk (fiberInitialSubcomplex (obj p).hom).ι rfl

private theorem range_le_fiberInitial {p : K ⟶ Y} (a : Z ⟶ obj p)
    (h : ∀ z : Z.left _⦋0⦌, IsFiberInitial (obj p).hom (a.left.app (op ⦋0⦌) z)) :
    Subcomplex.range a.left ≤ fiberInitialSubcomplex (obj p).hom := by
  exact range_le_fullSubcategory_of_vertices
    (fun x ↦ IsFiberInitial (obj p).hom (SSet.HomotopyCategory.objEquiv x))
    a.left h

private def fiberInitialLift {p : K ⟶ Y} (a : Z ⟶ obj p)
    (h : ∀ z : Z.left _⦋0⦌, IsFiberInitial (obj p).hom (a.left.app (op ⦋0⦌) z)) :
    Z ⟶ Over.mk (fiberInitialProjection (obj p).hom) :=
  Over.homMk (Subcomplex.lift a.left (range_le_fiberInitial a h)) (by
    change Subcomplex.lift a.left (range_le_fiberInitial a h) ≫
      (fiberInitialSubcomplex (obj p).hom).ι ≫ (obj p).hom = _
    rw [Subcomplex.lift_ι_assoc]
    exact Over.w a)

private theorem fiberInitialLift_comp {p : K ⟶ Y} (a : Z ⟶ obj p)
    (h : ∀ z : Z.left _⦋0⦌, IsFiberInitial (obj p).hom (a.left.app (op ⦋0⦌) z)) :
    fiberInitialLift a h ≫ fiberInitialInclusion p = a := by
  apply Over.OverMorphism.ext
  change Subcomplex.lift a.left (range_le_fiberInitial a h) ≫
    (fiberInitialSubcomplex (obj p).hom).ι = a.left
  exact Subcomplex.lift_ι _ _

/-- The full subcomplex of fiber-initial vertices represents fiberwise
colimiting extensions on every free parameter over the base. -/
def fiberwiseColimitExtensionEquiv {p : K ⟶ Y} (hY : IsCartesianFibration Y.hom)
    (Z : Over S) :
    (Z ⟶ Over.mk (fiberInitialProjection (obj p).hom)) ≃ FiberwiseColimitExtensions p Z where
  toFun a := ⟨homEquiv p Z (a ≫ fiberInitialInclusion p),
    (isFiberwiseColimitExtension_iff hY _).2 fun z ↦
      (mem_fiberInitialSubcomplex_zero (obj p).hom
        (a.left.app (op ⦋0⦌) z).val).1 (a.left.app (op ⦋0⦌) z).property⟩
  invFun d := fiberInitialLift ((homEquiv p Z).symm d.val)
    ((isFiberwiseColimitExtension_iff hY _).1 (by
      rw [Equiv.apply_symm_apply]
      exact d.property))
  left_inv a := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (fiberInitialSubcomplex (obj p).hom).ι).1
    change (fiberInitialLift ((homEquiv p Z).symm
      (homEquiv p Z (a ≫ fiberInitialInclusion p))) _ ≫ fiberInitialInclusion p).left =
        (a ≫ fiberInitialInclusion p).left
    rw [fiberInitialLift_comp, Equiv.symm_apply_apply]
  right_inv d := by
    apply Subtype.ext
    change homEquiv p Z (fiberInitialLift ((homEquiv p Z).symm d.val) _ ≫
      fiberInitialInclusion p) = d.val
    rw [fiberInitialLift_comp, Equiv.apply_symm_apply]

private def sectionFamilyOverEquiv (T : SSet.{u}) (p : K ⟶ Y) :
    { f : S ⊗ T ⟶ (fiberInitialSubcomplex (obj p).hom : SSet.{u}) //
      f ≫ fiberInitialProjection (obj p).hom = fst S T ≫ 𝟙 S } ≃
    (Over.mk (fst S T) ⟶ Over.mk (fiberInitialProjection (obj p).hom)) where
  toFun f := Over.homMk f.val (f.property.trans (Category.comp_id _))
  invFun f := ⟨f.left, (Over.w f).trans (Category.comp_id _).symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Over.OverMorphism.ext rfl

/-- Maps into the parameter space are exactly the fiberwise colimit
extensions with free parameter the product over the fixed base. -/
def fiberwiseColimitExtensionSpaceHomEquiv {p : K ⟶ Y}
    (hY : IsCartesianFibration Y.hom) (T : SSet.{u}) :
    (T ⟶ fiberwiseColimitExtensionSpace p) ≃
      FiberwiseColimitExtensions p (Over.mk (fst S T)) :=
  (sectionSpaceHomEquiv (fiberInitialProjection (obj p).hom) (𝟙 S) T).trans
    ((sectionFamilyOverEquiv T p).trans (fiberwiseColimitExtensionEquiv hY _))

/-- Reindexing the simplicial parameter precomposes the represented extension
by the free-factor map of the relative fat join. -/
theorem fiberwiseColimitExtensionSpaceHomEquiv_comp {p : K ⟶ Y}
    (hY : IsCartesianFibration Y.hom) {T U : SSet.{u}} (i : T ⟶ U)
    (a : U ⟶ fiberwiseColimitExtensionSpace p) :
    (fiberwiseColimitExtensionSpaceHomEquiv hY T (i ≫ a)).val.val =
      RelativeFatJoin.mapRight K (Over.mk (fst S T))
        (Over.homMk (S ◁ i) (CartesianMonoidalCategory.whiskerLeft_fst S i) :
          Over.mk (fst S T) ⟶ Over.mk (fst S U)) ≫
      (fiberwiseColimitExtensionSpaceHomEquiv hY U a).val.val := by
  let i' : Over.mk (fst S T) ⟶ Over.mk (fst S U) :=
    Over.homMk (S ◁ i) (CartesianMonoidalCategory.whiskerLeft_fst S i)
  let q := fiberInitialProjection (obj p).hom
  let fT := sectionFamilyOverEquiv T p (sectionSpaceHomEquiv q (𝟙 S) T (i ≫ a))
  let fU := sectionFamilyOverEquiv U p (sectionSpaceHomEquiv q (𝟙 S) U a)
  have hf : fT = i' ≫ fU := by
    apply Over.OverMorphism.ext
    exact sectionSpaceHomEquiv_comp_parameter q (𝟙 S) a i
  change (homEquiv p _ (fT ≫ fiberInitialInclusion p)).val =
    RelativeFatJoin.mapRight K _ i' ≫ (homEquiv p _ (fU ≫ fiberInitialInclusion p)).val
  rw [homEquiv_apply_val, homEquiv_apply_val, ← extend_naturality, hf, Category.assoc]

private def pointParameterIso (S : SSet.{u}) :
    Over.mk (fst S (Δ[0] : SSet.{u})) ≅ Over.mk (𝟙 S) :=
  Over.isoMk
    { hom := fst S (Δ[0] : SSet.{u})
      inv := lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · change (fst S (Δ[0] : SSet.{u}) ≫
            lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S)) ≫ fst S Δ[0] = fst S Δ[0]
          rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := CartesianMonoidalCategory.lift_fst _ _ }
    (Category.comp_id _)

/-- The vertices of the parameter space are precisely the extensions on
the relative fat join with the base. -/
def fiberwiseColimitExtensionSpaceVertexEquiv {p : K ⟶ Y}
    (hY : IsCartesianFibration Y.hom) :
    (fiberwiseColimitExtensionSpace p) _⦋0⦌ ≃
      FiberwiseColimitExtensions p (Over.mk (𝟙 S)) :=
  SSet.yonedaEquiv.symm.trans
    ((sectionSpaceHomEquiv (fiberInitialProjection (obj p).hom) (𝟙 S) Δ[0]).trans
      ((sectionFamilyOverEquiv Δ[0] p).trans
        (((pointParameterIso S).homCongr (Iso.refl _)).trans
          (fiberwiseColimitExtensionEquiv hY _))))

private theorem exists_isHInitial_vertexFiber {p : K ⟶ Y}
    (hY : IsCartesianFibration Y.hom)
    (h : ∀ s : S _⦋0⦌,
      ∃ c : (simplicialUndercategory (vertexDiagram p s)) _⦋0⦌,
        IsInfinityColimit (vertexDiagram p s) c)
    (s : S _⦋0⦌) :
    ∃ a : (pullback (obj p).hom (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌,
      SimplicialMap.IsHInitial a := by
  let d := vertexDiagram p s
  let e := vertexIso p (SSet.const s)
  let : InnerFibration Y.hom := hY.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  let : (((Over.pullback (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).obj Y).left).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd Y.hom (SSet.const s))
  let : (simplicialUndercategory d).Quasicategory :=
    quasicategory_simplicialUndercategory d
  obtain ⟨c, hc⟩ := h s
  have hc' : SimplicialMap.IsHInitial c :=
    (SimplicialMap.isHInitial_iff_isInitial c).2 hc
  obtain ⟨v, hv⟩ := (exists_isHInitial_simplicialUndercategory_iff d).1 ⟨c, hc'⟩
  exact ⟨e.inv.app (op ⦋0⦌) v, (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) v).2 hv⟩

private theorem trivialKanFibrations_sectionSpace_toPoint {A X Y : SSet.{u}}
    {q : X ⟶ Y} (hq : trivialKanFibrations q) (g : A ⟶ Y) :
    trivialKanFibrations (pullback.snd ((ihom A).map q) (functionSpaceDiagramPoint g)) := by
  apply trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq ⊢
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction A) i q).1
    (hq ((tensorLeft A).map i) (inferInstance : Mono ((tensorLeft A).map i)))

/-- **HTT Proposition 4.2.2.7.** If every strict-fiber diagram admits a
colimit, a coCartesian family of diagrams in a Cartesian fibration admits a
fiberwise colimit extension. Its simplicial set of extensions is Kan and
homotopy equivalent to the point. -/
theorem exists_fiberwiseColimitExtension {p : K ⟶ Y}
    (hK : IsCocartesianFibration K.hom) (hY : IsCartesianFibration Y.hom)
    (h : ∀ s : S _⦋0⦌,
      ∃ c : (simplicialUndercategory (vertexDiagram p s)) _⦋0⦌,
        IsInfinityColimit (vertexDiagram p s) c) :
    Nonempty (FiberwiseColimitExtensions p (Over.mk (𝟙 S))) ∧
      (fiberwiseColimitExtensionSpace p).KanComplex ∧
      HasSimplicialHomotopyInverse (terminal.from (fiberwiseColimitExtensionSpace p)) := by
  let q := fiberInitialProjection (obj p).hom
  have hq : trivialKanFibrations q :=
    (isCartesianFibration_structureMap hK p hY).trivialKanFibrations_fiberInitialProjection
      (exists_isHInitial_vertexFiber hY h)
  obtain ⟨a, ha⟩ := exists_section_of_trivialKanFibrations hq
  refine ⟨⟨fiberwiseColimitExtensionEquiv hY _ (Over.homMk a ha)⟩, ?_⟩
  let π : fiberwiseColimitExtensionSpace p ⟶ (Δ[0] : SSet.{u}) :=
    pullback.snd ((ihom S).map q) (functionSpaceDiagramPoint (𝟙 S))
  have hπ : trivialKanFibrations π := trivialKanFibrations_sectionSpace_toPoint hq (𝟙 S)
  let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have hterm : trivialKanFibrations (terminal.from (fiberwiseColimitExtensionSpace p)) := by
    simpa only [terminal.comp_from] using trivialKanFibrations.comp_mem _ _ hπ
      (trivialKanFibrations.of_isIso (terminal.from (Δ[0] : SSet.{u})))
  let hKan : (fiberwiseColimitExtensionSpace p).KanComplex := by
    change HomotopicalAlgebra.Fibration (terminal.from (fiberwiseColimitExtensionSpace p))
    rw [SSet.modelCategoryQuillen.fibration_iff]
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hterm
    intro A B i hi
    exact hterm i (SSet.modelCategoryQuillen.J_le_monomorphisms i hi)
  exact ⟨hKan, (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hterm⟩

end

end HigherToposTheory.ParametrizedFatUndercategory
