module

public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
public import HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter2.RightMappingSpaces

/-!
# The size of point fibers in the printed presheaf presentation
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableAdjointFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem small_printedPresheafJoinExtensions (A : SSet.{u}) {T U : SSet.{u+1}}
    [FunctorToTypes.Small.{u} (simplicialJoin T U)] (p : T ⟶ printedPresheaves A)
    (q : U ⟶ printedPresheaves A) :
    Small.{u} {c : simplicialJoin T U ⟶ printedPresheaves A //
      simplicialJoinInl T U ≫ c = p ∧ simplicialJoinInr T U ≫ c = q} := by
  classical
  let K := simplicialJoin T U
  let O := (SSet.uliftFunctor.{u+1,u}).obj A.op
  let Q := {c : K ⟶ printedPresheaves A //
    simplicialJoinInl T U ≫ c = p ∧ simplicialJoinInr T U ≫ c = q}
  by_cases hQ : Nonempty Q
  · let c₀ := Classical.choice hQ
    let : FunctorToTypes.Small.{u} O := fun d ↦
      small_of_injective (ULift.down_injective : Function.Injective
        (ULift.down : ULift.{u + 1} (A.op.obj d) → A.op.obj d))
    let : FunctorToTypes.Small.{u} (O ⊗ K) := fun d ↦
      inferInstanceAs (Small.{u} (O.obj d × K.obj d))
    have hc (c : Q) (t : K _⦋0⦌) : c.val.app (op ⦋0⦌) t = c₀.val.app (op ⦋0⦌) t := by
      rcases simplicialJoin_vertex_mem_range T U t with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.1.trans c₀.property.1.symm) (op ⦋0⦌)) z
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.2.trans c₀.property.2.symm) (op ⦋0⦌)) z
    let v : (O ⊗ K) _⦋0⦌ → spaces.{u} _⦋0⦌ := (uncurry c₀.val).app (op ⦋0⦌)
    let := small_maps_to_spaces_fixed_vertices v
    let encode (c : Q) :
        {g : O ⊗ K ⟶ spaces.{u} // ∀ t, g.app (op ⦋0⦌) t = v t} :=
      ⟨uncurry c.val, fun ⟨s, t⟩ ↦ by
        change (uncurry c.val).app (op ⦋0⦌) (s,t) = (uncurry c₀.val).app (op ⦋0⦌) (s,t)
        rw [uncurry_app_vertex, uncurry_app_vertex, hc]⟩
    exact small_of_injective (f := encode) fun c d h ↦
      Subtype.ext (uncurry_injective (congrArg Subtype.val h))
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact small_of_injective (f := fun _ : Q ↦ PUnit.unit) fun c _ _ ↦ isEmptyElim c

set_option backward.isDefEq.respectTransparency false in
/-- The strict mapping fiber of the actual presheaf category is degreewise
small when the source is small and the presheaf values are small. -/
theorem small_printedPresheafRightMappingSpace (A : SSet.{u})
    (x y : (printedPresheaves A) _⦋0⦌) :
    FunctorToTypes.Small.{u} (HigherToposTheory.rightMappingSpace x y) := by
  classical
  rintro ⟨⟨n⟩⟩
  let T := (Δ[n] : SSet.{u + 1})
  let K := simplicialJoin T (Δ[0] : SSet.{u + 1})
  let P := printedPresheaves A
  let E := simplicialOvercategoryFiberHomEquiv (SSet.const y : Δ[0] ⟶ P) (SSet.const x) T
  let Q := {c : K ⟶ P // simplicialJoinInl T Δ[0] ≫ c = SSet.const x ∧
    simplicialJoinInr T Δ[0] ≫ c = SSet.const y}
  let : FunctorToTypes.Small.{u} K := fun d ↦ small_of_injective
    (((simplicialJoinStdIso.{u+1} n 0).app d).toEquiv.injective)
  let : Small.{u} Q := small_printedPresheafJoinExtensions A _ _
  let encode (z : (HigherToposTheory.rightMappingSpace x y) _⦋n⦌) : Q :=
    let a := E (SSet.yonedaEquiv.symm z)
    ⟨a.val, a.property.1.trans (SSet.comp_const _ _), a.property.2⟩
  apply small_of_injective (f := encode)
  intro z w h
  exact SSet.yonedaEquiv.symm.injective (E.injective (Subtype.ext (congrArg Subtype.val h)))


set_option backward.isDefEq.respectTransparency false in
/-- The strict fibers of the point undercategory of the same presheaf category
are degreewise small as well. -/
theorem small_printedPresheafPointUnderFiber (A : SSet.{u})
    (x y : (printedPresheaves A) _⦋0⦌) :
    FunctorToTypes.Small.{u}
      (simplicialUndercategoryFiber (SSet.const x : Δ[0] ⟶ printedPresheaves A) (SSet.const y)) := by
  rintro ⟨⟨n⟩⟩
  let T := (Δ[n] : SSet.{u+1})
  let P := printedPresheaves A
  let E := simplicialUndercategoryFiberHomEquiv (SSet.const x : Δ[0] ⟶ P) (SSet.const y) T
  let : FunctorToTypes.Small.{u} (simplicialJoin (Δ[0] : SSet.{u+1}) T) := fun d ↦
    small_of_injective (((simplicialJoinStdIso.{u+1} 0 n).app d).toEquiv.injective)
  let := small_printedPresheafJoinExtensions A (SSet.const x : Δ[0] ⟶ P)
    (stdSimplex.isTerminalObj₀.from T ≫ SSet.const y)
  exact small_of_injective (E.injective.comp SSet.yonedaEquiv.symm.injective)

end HigherToposTheory.PresentableAdjointFunctor
