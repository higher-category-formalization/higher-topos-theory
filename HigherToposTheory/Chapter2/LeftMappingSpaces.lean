module

public import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
public import LeanFormalizations.Quasicategories.MappingSpacesKan
public import LeanFormalizations.Quasicategories.MappingSpaceTransport

/-!
# Point undercategory fibers and left mapping spaces

HTT Lemma 2.4.5.1 (April 9, 2017, printed p. 135, PDF p. 153) identifies
the strict undercategory fiber of a diagram on one vertex with the left
mapping space. The isomorphism intertwines the actual ambient-change maps
and transports homotopy invertibility in both directions.

We use Keima Akasaka's [pinned shared left mapping space](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/RepresentableColimitCocones.lean)
and its [Kan theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/MappingSpacesKan.lean).
The induced map agrees with the shared map by postcomposition of the
representing join maps. The full-faithfulness test uses this equality in
`HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness`.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories (joinExtensionsProjection leftMappingSpace leftMappingSpaceMap leftMappingSpaceHomEquiv
  leftMappingSpaceMap_homEquiv leftMappingSpaceHomEquiv_standard_val)

/-- The strict cocone fiber of a single vertex is the shared left mapping space. -/
def simplicialUndercategoryPointFiberIsoLeftMappingSpace {C : SSet.{u}} (a x : C _⦋0⦌) :
    simplicialUndercategoryFiber (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const x) ≅
      leftMappingSpace a x :=
  simplicialUndercategoryFiberIsoShared (SSet.const a) (SSet.const x)


/-- The left mapping-space comparison retains the actual undercategory leg. -/
@[reassoc]
theorem simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst {C : SSet.{u}}
    (a x : C _⦋0⦌) :
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace a x).hom ≫
        pullback.fst (joinExtensionsProjection (SSet.const a : Δ[0] ⟶ C)) (SSet.const x) =
      pullback.fst (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ C)) (SSet.const x) ≫
        (simplicialUndercategoryIsoShared (SSet.const a : Δ[0] ⟶ C)).hom :=
  simplicialUndercategoryFiberIsoShared_fst _ _

/-- The actual ambient-change map of the shared left mapping spaces. -/
def leftMappingSpacePostcomp {C D : SSet.{u}} (q : C ⟶ D) (a x : C _⦋0⦌) :
    leftMappingSpace a x ⟶ leftMappingSpace (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) x) :=
  sharedUndercategoryFiberPostcompTo (SSet.const (X := Δ[0]) a) q (SSet.const x)
    (SSet.const_comp a q) (SSet.const_comp x q)

/-- The strict-fiber comparison is the shared map induced on the actual left mapping spaces. -/
theorem leftMappingSpacePostcomp_eq_leftMappingSpaceMap {C D : SSet.{u}}
    (q : C ⟶ D) (a x : C _⦋0⦌) :
    leftMappingSpacePostcomp q a x = leftMappingSpaceMap q a x := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  let g : (Δ[n] : SSet.{u}) ⟶ leftMappingSpace a x := SSet.yonedaEquiv.symm z
  have h : g ≫ leftMappingSpacePostcomp q a x = g ≫ leftMappingSpaceMap q a x := by
    apply (leftMappingSpaceHomEquiv Δ[n] _ _).injective
    apply Subtype.ext
    rw [leftMappingSpaceMap_homEquiv, leftMappingSpaceHomEquiv_standard_val,
      leftMappingSpaceHomEquiv_standard_val]
    exact sharedUndercategoryFiberPostcompTo_joinMap (SSet.const a) q (SSet.const x)
      (SSet.const_comp a q) (SSet.const_comp x q) g
  simpa only [g, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
    congrArg SSet.yonedaEquiv h

/-- The point-fiber comparison commutes with the induced ambient maps. -/
theorem simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp {C D : SSet.{u}}
    (q : C ⟶ D) (a x : C _⦋0⦌) :
    simplicialUndercategoryFiberChange
        (r := SSet.const (q.app (op ⦋0⦌) a)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
        (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp]) (SSet.const x) (SSet.const_comp x q) ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace
          (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) x)).hom =
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace a x).hom ≫ leftMappingSpacePostcomp q a x :=
  simplicialUndercategoryFiberIsoShared_postcompTo (SSet.const a) q (SSet.const x)
    (SSet.const_comp a q) (SSet.const_comp x q)


open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse KanHomotopyCategory
  leftMappingSpace_kanComplex hasSimplicialHomotopyInverse_of_rlp_monomorphisms)

private theorem isIso_classOf_iso {A B : KanHomotopyCategory.{u}} (e : A.obj ≅ B.obj) :
    IsIso (KanHomotopyCategory.classOf (X := A) (Y := B) e.hom) := by
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  intro J K i _
  infer_instance

/-- The actual point-fiber comparison and the induced left mapping-space map
have equivalent simplicial homotopy-invertibility conditions. -/
theorem simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (q : C ⟶ D) (a x : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (simplicialUndercategoryFiberChange
        (r := SSet.const (q.app (op ⦋0⦌) a)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
        (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp]) (SSet.const x) (SSet.const_comp x q)) ↔
      HasSimplicialHomotopyInverse (leftMappingSpacePostcomp q a x) := by
  let a' := q.app (op ⦋0⦌) a
  let x' := q.app (op ⦋0⦌) x
  let U : KanHomotopyCategory.{u} :=
    ⟨_, kanComplex_simplicialUndercategoryFiber (SSet.const (X := Δ[0]) a) (SSet.const x)⟩
  let V : KanHomotopyCategory.{u} :=
    ⟨_, kanComplex_simplicialUndercategoryFiber (SSet.const (X := Δ[0]) a') (SSet.const x')⟩
  let U' : KanHomotopyCategory.{u} := ⟨_, leftMappingSpace_kanComplex a x⟩
  let V' : KanHomotopyCategory.{u} := ⟨_, leftMappingSpace_kanComplex a' x'⟩
  let e : U.obj ≅ U'.obj := simplicialUndercategoryPointFiberIsoLeftMappingSpace a x
  let d : V.obj ≅ V'.obj := simplicialUndercategoryPointFiberIsoLeftMappingSpace a' x'
  let f : U.obj ⟶ V.obj := simplicialUndercategoryFiberChange
      (r := SSet.const a') (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
      (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp]) (SSet.const x) (SSet.const_comp x q)
  let g : U'.obj ⟶ V'.obj := leftMappingSpacePostcomp q a x
  let ef : U ⟶ U' := KanHomotopyCategory.classOf e.hom
  let df : V ⟶ V' := KanHomotopyCategory.classOf d.hom
  let ff : U ⟶ V := KanHomotopyCategory.classOf f
  let gf : U' ⟶ V' := KanHomotopyCategory.classOf g
  have square : ff ≫ df = ef ≫ gf := by
    dsimp only [ff, df, ef, gf]
    rw [← KanHomotopyCategory.classOf_comp, ← KanHomotopyCategory.classOf_comp]
    exact congrArg (KanHomotopyCategory.classOf (X := U) (Y := V'))
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp q a x)
  let : IsIso ef := isIso_classOf_iso e
  let : IsIso df := isIso_classOf_iso d
  have hF := KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V) f
  have hG := KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U') (Y := V') g
  constructor
  · intro hf
    let : IsIso ff := hF.2 hf
    let : IsIso (ef ≫ gf) := square ▸ inferInstanceAs (IsIso (ff ≫ df))
    exact hG.1 (IsIso.of_isIso_comp_left ef gf)
  · intro hg
    let : IsIso gf := hG.2 hg
    let : IsIso (ff ≫ df) := square.symm ▸ inferInstanceAs (IsIso (ef ≫ gf))
    exact hF.1 (IsIso.of_isIso_comp_right ff df)

end

end HigherToposTheory
