module

public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# The shape functor on the homotopy category of `RTop`

[HTT Remark 7.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732). The remark says
that the shape is well defined up to equivalence (`shapeIso`) and that the construction of HTT
Remark 7.1.6.5 refines to a functor from `RTop` to the ∞-category `Pro(𝒮)`.

This file constructs the shape as a functor from the homotopy category of `RTop` to the homotopy
category of `Pro(𝒮)`. It does not construct the coherent functor of ∞-categories `RTop ⟶ Pro(𝒮)`.
The shape of an ∞-topos uses a geometric morphism to `𝒮`, whose existence is HTT Proposition
6.3.4.1 and is not proved here. So the functor depends on a choice `Q` of such geometric morphisms.

* `edgePushforward e`: the functor underlying an edge `e` of `rTop`, between the ∞-topoi at its
  endpoints. It is the pushforward of a geometric morphism
  (`exists_geometricMorphism_pushforward_eq`), it is the identity on degenerate edges
  (`edgePushforward_id`) and 2-simplices give homotopies to composites
  (`areHomotopic_edgePushforward_comp`).
* `shapeFunctor ι Q`: for a map `ι : K ⟶ rTop` and a choice `Q` of geometric morphisms to `𝒮` at
  the vertices of `K`, the functor `hK ⥤ hPro(𝒮)` which sends a vertex to its shape and an edge to
  the morphism of shapes of HTT Remark 7.1.6.5 (`shapeFunctor_map_homMk`). For `ι = 𝟙 rTop` this
  is a functor `hRTop ⥤ hPro(𝒮)`, given geometric morphisms to `𝒮` from all ∞-topoi.
* `shapeFunctorIso`: the functor does not depend on `Q`, up to the natural isomorphism given by
  `shapeIso`.
* `isIso_shapeFunctor_map_homMk_iff`: an edge goes to an isomorphism if and only if the geometric
  morphism is a shape equivalence. Equivalences of ∞-topoi go to isomorphisms
  (`isIso_shapeFunctor_map_homMk_of_categoricalEquivalences`).
* `toposesOverSpaces`: the full subcomplex of `rTop` on the ∞-topoi which admit a geometric
  morphism to `𝒮`, and `shapeFunctorOverSpaces`, the shape functor on its homotopy category
  for chosen geometric morphisms. By HTT Proposition 6.3.4.1 this subcomplex is all of `rTop`.
  It sends the vertex of an ∞-topos to its shape (`nonempty_shapeFunctorOverSpaces_obj_iso`).
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-! ### Edges of `rTop` -/

section Edges

variable {x y z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}

/-- The functor between the ∞-topoi at the endpoints of an edge of `rTop`. -/
@[expose] def edgePushforward (e : Edge x y) : vertexCarrier x.1 ⟶ vertexCarrier y.1 :=
  eqToHom (congrArg (fun v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦ vertexCarrier v.1) e.src_eq).symm ≫
    edgeFunctor e.edge.1 ≫
      eqToHom (congrArg (fun v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦ vertexCarrier v.1) e.tgt_eq)

/-- The functor of an edge of `rTop` is the pushforward of a geometric morphism. -/
theorem exists_geometricMorphism_pushforward_eq (e : Edge x y) :
    ∃ p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1),
      p.pushforward = edgePushforward e := by
  obtain ⟨s, hs, ht⟩ := e
  subst hs ht
  obtain ⟨p, hp⟩ := isGeometricMorphismEdge_of_mem_rTop s
  refine ⟨p, hp.trans ?_⟩
  change _ = eqToHom rfl ≫ edgeFunctor s.1 ≫ eqToHom rfl
  simp

private theorem eqToHom_comp_edgeFunctor_degenerate (v : (largeCatInfinity.{u}) _⦋0⦌)
    (s : (largeCatInfinity.{u}) _⦋1⦌) (hs : s = (largeCatInfinity.{u}).σ 0 v)
    (h₁ : vertexCarrier v = vertexCarrier ((largeCatInfinity.{u}).δ 1 s))
    (h₀ : vertexCarrier ((largeCatInfinity.{u}).δ 0 s) = vertexCarrier v) :
    eqToHom h₁ ≫ edgeFunctor s ≫ eqToHom h₀ = 𝟙 _ := by
  subst hs
  rw [edgeFunctor_degenerate v]
  simp

/-- The functor of a degenerate edge is the identity. -/
theorem edgePushforward_id (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    edgePushforward (Edge.id x) = 𝟙 _ :=
  eqToHom_comp_edgeFunctor_degenerate x.1 (Edge.id x).edge.1 rfl _ _

private theorem yonedaEquiv_symm_eq (s : (largeCatInfinity.{u}) _⦋1⦌)
    {A B : SmallQuasicategory.{u + 1}}
    (hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s) = A)
    (htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s) = B) :
    SSet.yonedaEquiv.symm s = ((catInfinity.edgeEquiv.{u + 1} A B).symm
      (eqToHom (congrArg Subtype.val hsrc).symm ≫ edgeFunctor s ≫
        eqToHom (congrArg Subtype.val htgt))).val := by
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.surjective s
  rw [Equiv.symm_apply_apply]
  exact coherentEdge_eq_symm e hsrc htgt

private theorem face_eq {n : ℕ} (s : (largeCatInfinity.{u}) _⦋n + 1⦌) (i : Fin (n + 2)) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s =
      SSet.yonedaEquiv.symm ((largeCatInfinity.{u}).δ i s) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem edge_eq (e : Edge x y) :
    SSet.yonedaEquiv.symm e.edge.1 = ((catInfinity.edgeEquiv.{u + 1}
      (catInfinity.vertexEquiv.{u + 1} x.1) (catInfinity.vertexEquiv.{u + 1} y.1)).symm
        (edgePushforward e)).val :=
  yonedaEquiv_symm_eq e.edge.1
    (congrArg (fun v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦ catInfinity.vertexEquiv.{u + 1} v.1)
      e.src_eq)
    (congrArg (fun v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦ catInfinity.vertexEquiv.{u + 1} v.1)
      e.tgt_eq)

/-- A 2-simplex of `rTop` gives a homotopy from the functor of its long edge to the composite of
the functors of the other two edges. -/
theorem areHomotopic_edgePushforward_comp {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    AreHomotopic (edgePushforward e₀₂) (edgePushforward e₀₁ ≫ edgePushforward e₁₂) := by
  refine areHomotopic_of_twoSimplex (SSet.yonedaEquiv.symm h.simplex.1) ?_ ?_ ?_
  · rw [face_eq, ← edge_eq e₀₁]
    exact congrArg (fun t ↦ SSet.yonedaEquiv.symm (Subtype.val t)) h.d₂
  · rw [face_eq, ← edge_eq e₁₂]
    exact congrArg (fun t ↦ SSet.yonedaEquiv.symm (Subtype.val t)) h.d₀
  · rw [face_eq, ← edge_eq e₀₂]
    exact congrArg (fun t ↦ SSet.yonedaEquiv.symm (Subtype.val t)) h.d₁

end Edges

/-! ### The shape functor -/

section Functor

variable {K : SSet.{u + 2}} (ι : K ⟶ rTop.{u})
  (Q : ∀ v : K _⦋0⦌, GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ v).1) spaces.{u})

/-- A geometric morphism whose pushforward is the functor of the image of an edge of `K`. -/
def edgeGeometricMorphism {x y : K _⦋0⦌} (e : Edge x y) :
    GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ x).1) (vertexCarrier (ι.app _ y).1) :=
  (exists_geometricMorphism_pushforward_eq (e.map ι)).choose

/-- The pushforward of `edgeGeometricMorphism ι e` is the functor of the edge. -/
theorem edgeGeometricMorphism_pushforward {x y : K _⦋0⦌} (e : Edge x y) :
    (edgeGeometricMorphism ι e).pushforward = edgePushforward (e.map ι) :=
  (exists_geometricMorphism_pushforward_eq (e.map ι)).choose_spec

/-- The pushforward of `edgeGeometricMorphism ι e` is homotopic to the functor of the edge. -/
theorem areHomotopic_edgeGeometricMorphism_pushforward {x y : K _⦋0⦌} (e : Edge x y) :
    AreHomotopic (edgeGeometricMorphism ι e).pushforward (edgePushforward (e.map ι)) := by
  rw [edgeGeometricMorphism_pushforward]
  exact .refl _

private theorem areHomotopic_inverseImage_edgeGeometricMorphism {x y : K _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ x).1) (vertexCarrier (ι.app _ y).1))
    (hp : AreHomotopic p.pushforward (edgePushforward (e.map ι))) :
    AreHomotopic (edgeGeometricMorphism ι e).inverseImage p.inverseImage :=
  ((edgeGeometricMorphism ι e).areHomotopic_pushforward_iff_inverseImage p).1
    ((edgeGeometricMorphism_pushforward ι e).symm ▸ hp.symm)

/-- The morphism of shapes of an edge of `K`. -/
def shapeEdgeMap {x y : K _⦋0⦌} (e : Edge x y) :
    HomotopyCategory.mk (toposShape (Q x)) ⟶ HomotopyCategory.mk (toposShape (Q y)) :=
  shapeMap (edgeGeometricMorphism ι e) (Q y) (Q x)

private theorem shapeEdgeMap_eq {x y : K _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ x).1) (vertexCarrier (ι.app _ y).1))
    (hp : AreHomotopic p.pushforward (edgePushforward (e.map ι))) :
    shapeEdgeMap ι Q e = shapeMap p (Q y) (Q x) :=
  shapeMap_congr _ _ _ (areHomotopic_inverseImage_edgeGeometricMorphism ι e p hp)

/-- The morphism of shapes of a degenerate edge is the identity. -/
theorem shapeEdgeMap_id (x : K _⦋0⦌) : shapeEdgeMap ι Q (Edge.id x) = 𝟙 _ := by
  have hx : IsInfinityTopos.{u, u + 1} (vertexCarrier (ι.app _ x).1) := (Q x).sourceTopos
  have h₁ : AreHomotopic (identityMorphism hx).pushforward (edgePushforward ((Edge.id x).map ι)) := by
    rw [Edge.map_id, edgePushforward_id]
    exact .refl _
  rw [shapeEdgeMap_eq ι Q _ _ h₁]
  exact shapeMap_id _ (.refl _)

/-- The morphisms of shapes of the edges of a 2-simplex are compatible with composition. -/
theorem shapeEdgeMap_comp {x₀ x₁ x₂ : K _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
    {e₀₂ : Edge x₀ x₂} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    shapeEdgeMap ι Q e₀₁ ≫ shapeEdgeMap ι Q e₁₂ = shapeEdgeMap ι Q e₀₂ := by
  refine (shapeMap_comp _ _ _ _ _).trans (shapeEdgeMap_eq ι Q e₀₂ _ ?_).symm
  change AreHomotopic ((edgeGeometricMorphism ι e₀₁).pushforward ≫
    (edgeGeometricMorphism ι e₁₂).pushforward) _
  rw [edgeGeometricMorphism_pushforward, edgeGeometricMorphism_pushforward]
  exact (areHomotopic_edgePushforward_comp (h.map ι)).symm

/-- **HTT Remark 7.1.6.6, on homotopy categories.** For a map `ι : K ⟶ rTop` and a geometric
morphism `Q v` to `𝒮` from the ∞-topos at each vertex `v` of `K`, the shape is a functor from the
homotopy category of `K` to the homotopy category of `Pro(𝒮)`. A vertex goes to its shape and an
edge goes to the morphism of shapes of HTT Remark 7.1.6.5. For `ι = 𝟙 rTop` this is a functor from
the homotopy category of `RTop`. This is not the coherent functor of ∞-categories of the remark. -/
@[expose] def shapeFunctor : K.HomotopyCategory ⥤ (proSpaces.{u} : SSet.{u + 1}).HomotopyCategory :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj K)
    (fun x ↦ HomotopyCategory.mk (toposShape (Q x)))
    (fun e ↦ shapeEdgeMap ι Q (Edge.ofTruncated e))
    (fun x ↦ shapeEdgeMap_id ι Q x)
    (fun h ↦ shapeEdgeMap_comp ι Q (Edge.CompStruct.ofTruncated h))

/-- The shape functor sends a vertex to the shape of its ∞-topos. -/
theorem shapeFunctor_obj_mk (x : K _⦋0⦌) :
    (shapeFunctor ι Q).obj (HomotopyCategory.mk x) = HomotopyCategory.mk (toposShape (Q x)) :=
  rfl

/-- **HTT Remark 7.1.6.6, on homotopy categories.** The shape functor sends an edge to the
morphism of shapes `shapeMap` of any geometric morphism whose pushforward is homotopic to the
functor of the edge. -/
theorem shapeFunctor_map_homMk {x y : K _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ x).1) (vertexCarrier (ι.app _ y).1))
    (hp : AreHomotopic p.pushforward (edgePushforward (e.map ι))) :
    (shapeFunctor ι Q).map (HomotopyCategory.homMk e) = shapeMap p (Q y) (Q x) :=
  (Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj K)
    (fun x ↦ HomotopyCategory.mk (toposShape (Q x)))
    (fun e ↦ shapeEdgeMap ι Q (Edge.ofTruncated e)) (fun x ↦ shapeEdgeMap_id ι Q x)
    (fun h ↦ shapeEdgeMap_comp ι Q (Edge.CompStruct.ofTruncated h)) e.toTruncated).trans
      (shapeEdgeMap_eq ι Q e p hp)

/-- An edge goes to an isomorphism if and only if a geometric morphism whose pushforward is
homotopic to its functor is a shape equivalence. -/
theorem isIso_shapeFunctor_map_homMk_iff {x y : K _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ x).1) (vertexCarrier (ι.app _ y).1))
    (hp : AreHomotopic p.pushforward (edgePushforward (e.map ι)))
    (q : GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ y).1) spaces.{u}) :
    IsIso ((shapeFunctor ι Q).map (HomotopyCategory.homMk e)) ↔ IsShapeEquivalence p q := by
  rw [shapeFunctor_map_homMk ι Q e p hp]
  exact (isShapeEquivalence_iff p q (Q y) (Q x)).symm

/-- An edge whose functor is an equivalence of ∞-categories goes to an isomorphism of shapes. -/
theorem isIso_shapeFunctor_map_homMk_of_categoricalEquivalences {x y : K _⦋0⦌} (e : Edge x y)
    (he : SSet.categoricalEquivalences (edgePushforward (e.map ι))) :
    IsIso ((shapeFunctor ι Q).map (HomotopyCategory.homMk e)) := by
  have hX : IsInfinityTopos.{u, u + 1} (vertexCarrier (ι.app _ x).1) := (Q x).sourceTopos
  have hY : IsInfinityTopos.{u, u + 1} (vertexCarrier (ι.app _ y).1) := (Q y).sourceTopos
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_geometricMorphism_of_equivalence hX hY he
  rw [isIso_shapeFunctor_map_homMk_iff ι Q e φ (hφ ▸ .refl _) (Q y)]
  refine isShapeEquivalence_of_categoricalEquivalences _ _ ?_
  have := quasicategory_of_isInfinityTopos hX
  have := quasicategory_of_isInfinityTopos hY
  exact (categoricalEquivalences_iff_exists_inverse φ.inverseImage).2
    ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩

variable (Q' : ∀ v : K _⦋0⦌, GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ v).1) spaces.{u})

/-- The natural transformation between the shape functors for two choices of the geometric
morphisms to `𝒮`, with components `shapeIso`. -/
@[expose] def shapeFunctorHom : shapeFunctor ι Q ⟶ shapeFunctor ι Q' :=
  Truncated.HomotopyCategory.mkNatTrans (V := (truncation 2).obj K)
    (fun x ↦ (shapeIso (Q x) (Q' x)).hom)
    (fun x y e ↦ by
      change (shapeFunctor ι Q).map (HomotopyCategory.homMk (Edge.ofTruncated e)) ≫ _ =
        _ ≫ (shapeFunctor ι Q').map (HomotopyCategory.homMk (Edge.ofTruncated e))
      have hp := areHomotopic_edgeGeometricMorphism_pushforward ι (Edge.ofTruncated e)
      rw [shapeFunctor_map_homMk ι Q _ _ hp, shapeFunctor_map_homMk ι Q' _ _ hp]
      exact (shapeIso_hom_comp_shapeMap _ (Q y) (Q' y) (Q x) (Q' x)).symm)

/-- The natural transformations `shapeFunctorHom` for `Q, Q'` and for `Q', Q` are inverse. -/
theorem shapeFunctorHom_comp :
    shapeFunctorHom ι Q Q' ≫ shapeFunctorHom ι Q' Q = 𝟙 _ := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  change (shapeIso (Q x) (Q' x)).hom ≫ (shapeIso (Q' x) (Q x)).hom = 𝟙 _
  have h : (shapeIso (Q' x) (Q x)).hom = (shapeIso (Q x) (Q' x)).inv := by
    rw [shapeIso_hom, shapeIso_inv]
  rw [h]
  exact (shapeIso (Q x) (Q' x)).hom_inv_id

/-- **The shape functor does not depend on the choice of the geometric morphisms to `𝒮`.** The
equivalences `shapeIso` of HTT Remark 7.1.6.6 form a natural isomorphism between the shape
functors for two choices. -/
@[expose] def shapeFunctorIso : shapeFunctor ι Q ≅ shapeFunctor ι Q' where
  hom := shapeFunctorHom ι Q Q'
  inv := shapeFunctorHom ι Q' Q
  hom_inv_id := shapeFunctorHom_comp ι Q Q'
  inv_hom_id := shapeFunctorHom_comp ι Q' Q

/-- The components of `shapeFunctorIso` are the equivalences `shapeIso`. -/
theorem shapeFunctorIso_hom_app_mk (x : K _⦋0⦌) :
    (shapeFunctorIso ι Q Q').hom.app (HomotopyCategory.mk x) = (shapeIso (Q x) (Q' x)).hom :=
  rfl

end Functor

/-! ### ∞-topoi with a geometric morphism to `𝒮` -/

/-- The full subcomplex of `rTop` on the ∞-topoi which admit a geometric morphism to `𝒮`. By HTT
Proposition 6.3.4.1, which is not proved here, it is all of `rTop`. -/
@[expose] def toposesOverSpaces : (rTop.{u} : SSet.{u + 2}).Subcomplex where
  obj n := { σ | ∀ i : Fin (n.unop.len + 1), Nonempty (GeometricMorphism.{u, u + 1}
    (vertexCarrier ((rTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ).1)
      spaces.{u}) }
  map {n m} β := by
    intro σ hσ i
    have hconst : (SimplexCategory.const ⦋0⦌ m.unop i) ≫ β.unop =
        SimplexCategory.const ⦋0⦌ n.unop (β.unop.toOrderHom i) := by
      ext k; fin_cases k; rfl
    have hmap : (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ m.unop i).op
        ((rTop.{u} : SSet.{u + 2}).map β σ) = (rTop.{u} : SSet.{u + 2}).map
          (SimplexCategory.const ⦋0⦌ n.unop (β.unop.toOrderHom i)).op σ := by
      have h₁ := sset_map_comp_apply (SimplexCategory.const ⦋0⦌ m.unop i) β.unop σ
      rw [hconst] at h₁
      exact h₁
    change Nonempty (GeometricMorphism.{u, u + 1} (vertexCarrier ((rTop.{u} : SSet.{u + 2}).map
      (SimplexCategory.const ⦋0⦌ m.unop i).op ((rTop.{u} : SSet.{u + 2}).map β σ)).1) spaces.{u})
    rw [hmap]
    exact hσ _

/-- Every vertex of `toposesOverSpaces` admits a geometric morphism to `𝒮`. -/
theorem nonempty_geometricMorphism_of_mem_toposesOverSpaces
    (v : (toposesOverSpaces.{u} : SSet.{u + 2}) _⦋0⦌) :
    Nonempty (GeometricMorphism.{u, u + 1} (vertexCarrier v.1.1) spaces.{u}) := by
  have h := v.2 0
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext k; fin_cases k; rfl
  rwa [hid, sset_map_id_apply] at h

/-- A vertex of `rTop` lies in `toposesOverSpaces` if its ∞-topos admits a geometric morphism to
`𝒮`. -/
theorem mem_toposesOverSpaces_of_nonempty (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (h : Nonempty (GeometricMorphism.{u, u + 1} (vertexCarrier v.1) spaces.{u})) :
    v ∈ toposesOverSpaces.{u}.obj (op ⦋0⦌) := by
  intro i
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := by
    ext k; fin_cases k; fin_cases i; rfl
  rwa [hid, sset_map_id_apply]

/-- **HTT Remark 7.1.6.6, on homotopy categories.** The shape functor from the homotopy category
of the ∞-topoi which admit a geometric morphism to `𝒮`, for chosen such geometric morphisms. By
`shapeFunctorIso` the choice does not matter up to natural isomorphism. -/
@[expose] def shapeFunctorOverSpaces :
    (toposesOverSpaces.{u} : SSet.{u + 2}).HomotopyCategory ⥤
      (proSpaces.{u} : SSet.{u + 1}).HomotopyCategory :=
  shapeFunctor toposesOverSpaces.{u}.ι
    (fun v ↦ (nonempty_geometricMorphism_of_mem_toposesOverSpaces v).some)

private theorem vertexCarrier_toposVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    vertexCarrier (toposVertex hX).1 = X := by
  simp only [toposVertex, vertexCarrier, Equiv.apply_symm_apply, toSmallQuasicategory]

/-- The vertex of an ∞-topos with a geometric morphism to `𝒮` lies in `toposesOverSpaces`. -/
theorem toposVertex_mem_toposesOverSpaces {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    toposVertex q.sourceTopos ∈ toposesOverSpaces.{u}.obj (op ⦋0⦌) := by
  refine mem_toposesOverSpaces_of_nonempty _ ?_
  rw [vertexCarrier_toposVertex]
  exact ⟨q⟩

private theorem nonempty_toposShape_iso_of_eq {X Y : SSet.{u + 1}} (h : Y = X)
    (q' : GeometricMorphism.{u, u + 1} Y spaces.{u}) (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty (HomotopyCategory.mk (toposShape q') ≅ HomotopyCategory.mk (toposShape q)) := by
  subst h
  exact ⟨shapeIso q' q⟩

/-- The shape functor `shapeFunctorOverSpaces` sends the vertex of an ∞-topos `X` to the shape of
`X`, computed with any geometric morphism `q` from `X` to `𝒮`. -/
theorem nonempty_shapeFunctorOverSpaces_obj_iso {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty (shapeFunctorOverSpaces.obj
        (HomotopyCategory.mk ⟨toposVertex q.sourceTopos, toposVertex_mem_toposesOverSpaces q⟩) ≅
      HomotopyCategory.mk (toposShape q)) :=
  nonempty_toposShape_iso_of_eq (vertexCarrier_toposVertex q.sourceTopos) _ q

end

end HigherToposTheory.ToposShape
