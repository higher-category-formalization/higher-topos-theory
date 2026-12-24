module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.GroupTheory.EckmannHilton

/-!
# Natural monoid structures on commutative group objects

Let `A` be a category with finite products, and let `F : Z ⥤ CommGrp A` be a full and essentially
surjective functor. We compare the group structure of `F z` with any other structure of a monoid
object on the same underlying object.

- `isMonHom_of_natural`: if the other structure is natural in `z`, then it is equal to the group
  structure of `F z`. The other structure is given on objects `M z` which are isomorphic to the
  images of `F z` under a functor `J : A ⥤ B` which preserves finite products.

The multiplication `F z × F z ⟶ F z` is a homomorphism of commutative group objects, so it comes
from a morphism `w ⟶ z` of `Z`. By naturality it is a homomorphism for the other structure as well.
This is the hypothesis of the Eckmann-Hilton argument (`isMonHom_of_mul_isMonHom`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherToposTheory

variable {Z : Type u₁} [Category.{v₁} Z] {A : Type u₂} [Category.{v₂} A]
  [CartesianMonoidalCategory A] {B : Type u₃} [Category.{v₃} B] [CartesianMonoidalCategory B]

/-- An isomorphism which is compatible with the multiplications is compatible with the units. -/
theorem isMonHom_of_comp_mul {M N : B} [MonObj M] [MonObj N] (e : M ≅ N)
    (h : ∀ {T : B} (a b : T ⟶ M), (a * b) ≫ e.hom = (a ≫ e.hom) * (b ≫ e.hom)) :
    IsMonHom e.hom := by
  have h1 {T : B} : (1 : T ⟶ M) ≫ e.hom = 1 := by
    have h₂ := h (T := T) 1 ((1 : T ⟶ N) ≫ e.inv)
    simpa using h₂.symm
  refine ⟨?_, ?_⟩
  · have := h1 (T := 𝟙_ B)
    simpa [Hom.one_def, toUnit_unit] using this
  · have := h (fst M M) (snd M M)
    simpa [Hom.mul_def, lift_fst_comp_snd_comp] using this

/-- **The Eckmann-Hilton argument.** Let `N` and `M` be monoid objects and `α : N ≅ M` an
isomorphism of the underlying objects. Suppose that the multiplication of `N` corresponds under `α`
to a homomorphism `m : N × N ⟶ M` for the product structure on `N × N` transported from `M`: there
are an object `M'` with a structure of a monoid object, an isomorphism `α' : N' ≅ M'` and
homomorphisms `m₁`, `m₂`, `m` which correspond to the projections and to the multiplication. Then
`α` is a homomorphism. -/
theorem isMonHom_of_mul_isMonHom {N N' M M' : B} [MonObj N] [MonObj M] [MonObj M'] (α : N ≅ M)
    (α' : N' ≅ M')
    (r₁ r₂ : N' ⟶ N) (m₁ m₂ m : M' ⟶ M) [IsMonHom m₁] [IsMonHom m₂] [IsMonHom m]
    (h₁ : r₁ ≫ α.hom = α'.hom ≫ m₁) (h₂ : r₂ ≫ α.hom = α'.hom ≫ m₂)
    (h : (r₁ * r₂) ≫ α.hom = α'.hom ≫ m)
    (hr : ∀ {T : B} (a b : T ⟶ N), ∃ c : T ⟶ N', c ≫ r₁ = a ∧ c ≫ r₂ = b) :
    IsMonHom α.hom := by
  have hm {T : B} (f : M' ⟶ M) [IsMonHom f] (a b : T ⟶ M') : (a * b) ≫ f = (a ≫ f) * (b ≫ f) :=
    MonObj.mul_comp a b f
  refine isMonHom_of_comp_mul α fun {T} a b ↦ ?_
  let m' : (T ⟶ N) → (T ⟶ N) → (T ⟶ N) := fun a b ↦ ((a ≫ α.hom) * (b ≫ α.hom)) ≫ α.inv
  have hu : EckmannHilton.IsUnital m' (1 ≫ α.inv) := by
    exact { left_id := fun a ↦ by simp [m'], right_id := fun a ↦ by simp [m'] }
  have key : m' = (· * ·) := by
    refine EckmannHilton.mul hu EckmannHilton.MulOneClass.isUnital fun a b c d ↦ ?_
    obtain ⟨p, rfl, rfl⟩ := hr a b
    obtain ⟨q, rfl, rfl⟩ := hr c d
    let t : T ⟶ N' := ((p ≫ α'.hom) * (q ≫ α'.hom)) ≫ α'.inv
    have ht (r : N' ⟶ N) (f : M' ⟶ M) [IsMonHom f] (H : r ≫ α.hom = α'.hom ≫ f) :
        m' (p ≫ r) (q ≫ r) = t ≫ r := by
      rw [← cancel_mono α.hom]
      simp only [m', t, Category.assoc, Iso.inv_hom_id, Category.comp_id, H,
        Iso.inv_hom_id_assoc, hm]
    change m' (_ * _) (_ * _) = m' _ _ * m' _ _
    rw [← MonObj.comp_mul, ← MonObj.comp_mul, ht _ m h, ht _ m₁ h₁, ht _ m₂ h₂, MonObj.comp_mul]
  have := congrArg (· ≫ α.hom) (congrFun (congrFun key a) b)
  simpa [m'] using this.symm

/-- Let `E` be a functor which preserves finite products and `M` a monoid object. An isomorphism
`E M ≅ N` is a homomorphism if it is compatible with the product of the two projections
`M × M ⟶ M`. -/
theorem isMonHom_of_map_fst_mul_snd (E : A ⥤ B) [E.Monoidal] {M : A} [MonObj M] {N : B} [MonObj N]
    (e : E.obj M ≅ N) (h : E.map (fst M M * snd M M) ≫ e.hom =
      (E.map (fst M M) ≫ e.hom) * (E.map (snd M M) ≫ e.hom)) :
    letI := E.monObjObj M; IsMonHom e.hom := by
  let _ := E.monObjObj M
  refine isMonHom_of_comp_mul e fun {T} a b ↦ ?_
  let c : T ⟶ E.obj (M ⊗ M) := lift a b ≫ Functor.LaxMonoidal.μ E M M
  have h₁ : c ≫ E.map (fst M M) = a := by simp [c, Functor.Monoidal.μ_fst]
  have h₂ : c ≫ E.map (snd M M) = b := by simp [c, Functor.Monoidal.μ_snd]
  have h' := congrArg (c ≫ ·) h
  simp only [Functor.map_mul, MonObj.comp_mul, ← Category.assoc, h₁, h₂] at h'
  exact h'

/-- **Natural monoid structures.** Let `F : Z ⥤ CommGrp A` be full and essentially surjective, and
let `J : A ⥤ B` preserve finite products. Suppose that every `M z` is a monoid object of `B`, and
that `α z` is an isomorphism from the image of the object underlying `F z` to `M z` such that every
morphism of `Z` induces a homomorphism of the `M z`. Then `α z` is a homomorphism. -/
theorem isMonHom_of_natural [BraidedCategory A] (F : Z ⥤ CommGrp A) [F.Full] [F.EssSurj]
    (J : A ⥤ B) [J.Monoidal] (M : Z → B) [∀ z, MonObj (M z)] (α : ∀ z, J.obj (F.obj z).X ≅ M z)
    (hM : ∀ {z w : Z} (f : z ⟶ w),
      IsMonHom ((α z).inv ≫ J.map (F.map f).hom.hom.hom ≫ (α w).hom))
    (z : Z) : letI := J.monObjObj (F.obj z).X; IsMonHom (α z).hom := by
  let _ (z) := J.monObjObj (F.obj z).X
  let G := F.obj z
  let W : CommGrp A := ⟨G.X ⊗ G.X⟩
  let mk (g : G.X ⊗ G.X ⟶ G.X) (hg : IsMonHom g) : W ⟶ G :=
    InducedCategory.homMk (Grp.homMk (A := W.toGrp) (B := G.toGrp) g)
  let w := F.objPreimage W
  let i : F.obj w ≅ W := F.objObjPreimageIso W
  let i' : (F.obj w).X ≅ G.X ⊗ G.X := (CommGrp.forget A).mapIso i
  have hF (g : G.X ⊗ G.X ⟶ G.X) (hg : IsMonHom g) :
      (F.map (F.preimage (i.hom ≫ mk g hg))).hom.hom.hom = i'.hom ≫ g := by
    rw [F.map_preimage]
    rfl
  let m (g : G.X ⊗ G.X ⟶ G.X) (hg : IsMonHom g) : M w ⟶ M z :=
    (α w).inv ≫ J.map (F.map (F.preimage (i.hom ≫ mk g hg))).hom.hom.hom ≫ (α z).hom
  have hm (g : G.X ⊗ G.X ⟶ G.X) (hg : IsMonHom g) : IsMonHom (m g hg) := hM _
  have H (g : G.X ⊗ G.X ⟶ G.X) (hg : IsMonHom g) :
      J.map (i'.hom ≫ g) ≫ (α z).hom = (α w).hom ≫ m g hg := by
    rw [Iso.hom_inv_id_assoc, hF]
  have h₁ := H (fst G.X G.X) inferInstance
  have h₂ := H (snd G.X G.X) inferInstance
  have h₃ := H μ[G.X] inferInstance
  have := hm (fst G.X G.X) inferInstance
  have := hm (snd G.X G.X) inferInstance
  have := hm μ[G.X] inferInstance
  refine isMonHom_of_mul_isMonHom (α z) (α w) _ _ (m (fst G.X G.X) inferInstance)
    (m (snd G.X G.X) inferInstance) (m μ[G.X] inferInstance) h₁ h₂ ?_ fun {T} a b ↦ ?_
  · refine Eq.trans ?_ h₃
    rw [← Functor.map_mul, ← MonObj.comp_mul, ← MonObj.mul_eq_mul]
  · refine ⟨lift a b ≫ Functor.LaxMonoidal.μ J _ _ ≫ J.map i'.inv, ?_, ?_⟩
    · simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
      exact (congrArg (lift a b ≫ ·) (Functor.Monoidal.μ_fst J G.X G.X)).trans (lift_fst a b)
    · simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
      exact (congrArg (lift a b ≫ ·) (Functor.Monoidal.μ_snd J G.X G.X)).trans (lift_snd a b)

end HigherToposTheory
