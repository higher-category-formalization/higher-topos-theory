import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter3.CatInfinityTriangles

/-!
Examples for HTT Definition 3.0.0.1 and Remarks 3.0.0.2–3.0.0.5.

* The functor from the point to `Δ[1]` picking the vertex `1` is an edge of `Cat∞` between two
  distinct objects.
* The natural transformation from the constant functor at `0` to the constant functor at `1`
  on `Δ[1]` is not invertible. It is an edge of `Fun(Δ[1], Δ[1])` that does not lie in the hom
  object of `Cat∞^Δ`.
* The constant natural transformation along the invertible edge of the walking isomorphism
  does lie in the hom object.
* The degenerate triangle on the first edge is a 2-simplex of `Cat∞`; its long face and the
  composite of its short faces are joined by an invertible natural transformation.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory EnrichedCategory
  HigherToposTheory SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace CatInfinityExamples

noncomputable section

/-- The point `Δ[0]`, the nerve of the one-object category, as a small quasicategory. -/
abbrev point : SmallQuasicategory.{u} := ⟨Δ[0], inferInstance⟩

/-- The interval `Δ[1]`, the nerve of `Fin 2`, as a small quasicategory. -/
abbrev interval : SmallQuasicategory.{u} := ⟨Δ[1], inferInstance⟩

/-- The walking isomorphism as a small quasicategory. -/
abbrev walkingIso : SmallQuasicategory.{u} := ⟨coherentIso, inferInstance⟩

-- Remarks 3.0.0.3 and 3.0.0.4: `Cat∞` is a quasicategory whose vertices are the small
-- quasicategories.
example : catInfinity.{u}.Quasicategory := inferInstance
example : catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm interval.{u}) = interval := by
  simp

/-! ### A functor as an edge of `Cat∞` -/

/-- The vertex `1` of `Δ[1]`, as an edge of `Cat∞` from the point to the interval. -/
def vertexOneEdge : CoherentNerveEdge (show catInfinitySimplicial.{u} from point) interval :=
  (catInfinity.edgeEquiv _ _).symm (stdSimplex.δ 0)

/-- The point and the interval are different small quasicategories, so `vertexOneEdge` joins
two different vertices of `Cat∞`. -/
theorem point_ne_interval : point.{u} ≠ interval := by
  intro h
  have h₀ := congrArg (fun X : SmallQuasicategory.{u} ↦ X.1 _⦋0⦌) h
  have := Fintype.card_congr
    (stdSimplex.obj₀Equiv.symm.trans ((Equiv.cast h₀).trans stdSimplex.obj₀Equiv) :
      Fin 1 ≃ Fin 2)
  simp at this

example : catInfinity.vertexEquiv (catInfinity.{u}.δ 1 (SSet.yonedaEquiv vertexOneEdge.val)) ≠
    catInfinity.vertexEquiv (catInfinity.{u}.δ 0 (SSet.yonedaEquiv vertexOneEdge.val)) := by
  have h₀ := vertexOneEdge.{u}.property.1
  have h₁ := vertexOneEdge.{u}.property.2
  rw [← SSet.yonedaEquiv_naturality] at h₀ h₁
  exact fun h ↦ point_ne_interval (h₀.symm.trans (h.trans h₁))

/-! ### Constant natural transformations -/

section Constant

variable (C D : SmallQuasicategory.{u})

/-- Constant functors: the transpose of the projection `C↑ × D↑ ⟶ D↑`. -/
abbrev constFun : catInfinity.lift D ⟶ catInfinity.funSpace C D :=
  curry (snd (catInfinity.lift C) (catInfinity.lift D))

/-- Evaluation at a vertex `x` of `C↑`. -/
abbrev evalAt (x : catInfinity.lift C _⦋0⦌) : catInfinity.funSpace C D ⟶ catInfinity.lift D :=
  lift (SSet.const x) (𝟙 _) ≫ (ihom.ev (catInfinity.lift C)).app (catInfinity.lift D)

variable {C D}

theorem constFun_evalAt (x : catInfinity.lift C _⦋0⦌) : constFun C D ≫ evalAt C D x = 𝟙 _ := by
  rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    show lift (SSet.const x) (constFun C D) =
      lift (SSet.const x) (𝟙 _) ≫ (catInfinity.lift C ◁ constFun C D) by
        rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- The constant natural transformation along an edge `s` of `D↑` lies in the hom object of
`Cat∞^Δ` exactly when `s` is invertible, as soon as `C` has a vertex. -/
theorem constFun_mem_range_homInclusion_iff (x : catInfinity.lift C _⦋0⦌)
    (s : catInfinity.lift D _⦋1⦌) :
    (constFun C D).app _ s ∈ (Subcomplex.range (catInfinity.homInclusion C D)).obj _ ↔
      s ∈ (equivalenceCore (catInfinity.lift D)).obj _ := by
  rw [catInfinity.range_homInclusion]
  constructor
  · intro h
    have := ((equivalenceCoreMap (evalAt C D x)).app _ ⟨_, h⟩).2
    change (constFun C D ≫ evalAt C D x).app _ s ∈ _ at this
    rwa [constFun_evalAt] at this
  · intro h
    exact ((equivalenceCoreMap (constFun C D)).app _ ⟨_, h⟩).2

end Constant

/-- The vertex `0` of `Δ[1]`, lifted to `SSet.{u + 1}`. -/
abbrev intervalZero : catInfinity.lift interval.{u} _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)

/-- The nondegenerate edge of `Δ[1]`, lifted to `SSet.{u + 1}`. -/
abbrev intervalEdge : catInfinity.lift interval.{u} _⦋1⦌ :=
  ULift.up (stdSimplex.edge 1 0 1 (by decide))

/-- The invertible edge of the walking isomorphism, lifted to `SSet.{u + 1}`. -/
abbrev isoEdge : catInfinity.lift walkingIso.{u} _⦋1⦌ := ULift.up coherentIso.hom.edge

/-- The nondegenerate edge of `Δ[1]` is not invertible: an inverse would be an edge from `1`
to `0`, and edges of `Δ[1]` are monotone. This is the argument of the private
`not_isCartesianEdge_toPoint` in `HigherToposTheory.Chapter3.MarkedCartesianFibrations`. -/
theorem edge_not_mem_equivalenceCore :
    stdSimplex.edge 1 0 1 (by decide) ∉ (equivalenceCore (Δ[1] : SSet.{u})).obj (op ⦋1⦌) := by
  rw [edge_mem_equivalenceCore_iff]
  rintro ⟨I⟩
  have hs : I.inv.edge 0 = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) I.inv.src_eq
  have ht : I.inv.edge 1 = 0 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) I.inv.tgt_eq
  have le : I.inv.edge 0 ≤ I.inv.edge 1 :=
    stdSimplex.monotone_apply I.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

/-- HTT Remark 3.0.0.4: the transformation from the constant functor at `0` to the constant
functor at `1` on `Δ[1]` is an edge of `Fun(Δ[1]↑, Δ[1]↑)` outside the hom object of
`Cat∞^Δ`. -/
theorem constEdge_not_mem :
    (constFun interval.{u} interval).app _ intervalEdge ∉
      (Subcomplex.range (catInfinity.homInclusion interval interval)).obj _ := by
  rw [constFun_mem_range_homInclusion_iff intervalZero, mem_equivalenceCore_uliftFunctor_iff]
  exact edge_not_mem_equivalenceCore

/-- The constant transformation along the invertible edge of the walking isomorphism lies in
the hom object of `Cat∞^Δ`. -/
theorem constIsoEdge_mem :
    (constFun interval.{u} walkingIso).app _ isoEdge ∈
      (Subcomplex.range (catInfinity.homInclusion interval walkingIso)).obj _ := by
  rw [constFun_mem_range_homInclusion_iff intervalZero, mem_equivalenceCore_uliftFunctor_iff,
    edge_mem_equivalenceCore_iff]
  exact ⟨coherentIso.invStructHom.ofEq rfl⟩

/-! ### A 2-simplex of `Cat∞` -/

/-- The degenerate 2-simplex of `Cat∞` on `vertexOneEdge`, with vertices the point, the point
and the interval. -/
def degenerateTriangle : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
  stdSimplex.map (SimplexCategory.σ 0) ≫ vertexOneEdge.val

/-- HTT Remark 3.0.0.4 on a concrete 2-simplex: its boundary consists of three functors, and
there is an invertible natural transformation from the long face to the composite of the two
short faces. -/
example : ∃ (C₀ C₁ C₂ : SmallQuasicategory.{u}) (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1)
    (h : C₀.1 ⟶ C₂.1),
    boundary.ι 1 ≫ (boundary 2).ι ≫ degenerateTriangle.{u} =
      ((catInfinity.edgeEquiv C₀ C₂).symm h).val ∧
    ∃ e : Edge (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
        (curry' ((SSet.uliftFunctor.{u + 1, u}).map h)))
        (SSet.unitHomEquiv (catInfinity.funSpace C₀ C₂)
          (curry' ((SSet.uliftFunctor.{u + 1, u}).map (f ≫ g)))),
      IsIso (HomotopyCategory.homMk e) := by
  obtain ⟨C₀, C₁, C₂, f, g, h, hf, hg, hh⟩ :=
    catInfinity.exists_boundary_functors ((boundary 2).ι ≫ degenerateTriangle.{u})
  exact ⟨C₀, C₁, C₂, f, g, h, hh,
    (catInfinity.exists_twoSimplex_iff _ hf hg hh).1 ⟨degenerateTriangle, rfl⟩⟩

end

end CatInfinityExamples
